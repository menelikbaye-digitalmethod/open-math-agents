import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Basic

/-!
# Isomorphic simplicial extensions: conjecture CC_GEN

Source: https://mathoverflow.net/questions/485899

This is precisely conjecture CC_GEN from the source: adjoining a disjoint
complete graph and joining every new vertex to a prescribed vertex subset.
The clique has positive size. Finite graphs are represented on `Fin n`.
The conclusion says that an automorphism of the base graph carries the
first subset onto the second. The separate conjecture CC_ONE restricts
both subsets to singletons and is not the statement formalized here.

The source already records a negative answer to CC_GEN using the classical
pseudosimilar-vertex phenomenon; no new mathematical discovery is claimed.
-/

namespace OMA.S_mo_485899

/-- Attach a disjoint `p`-clique, with each new vertex adjacent to exactly
the members of `A` in the original graph. -/
def simplicialExtension {n : ℕ} (H : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (p : ℕ) : SimpleGraph (Fin n ⊕ Fin p) where
  Adj u v := match u, v with
    | .inl x, .inl y => H.Adj x y
    | .inr i, .inr j => i ≠ j
    | .inl x, .inr _ => x ∈ A
    | .inr _, .inl y => y ∈ A
  symm := ⟨by
    intro u v h
    cases u with
    | inl x => cases v with
      | inl y => exact H.adj_symm h
      | inr j => exact h
    | inr i => cases v with
      | inl y => exact h
      | inr j => exact Ne.symm h⟩
  loopless := ⟨by
    intro u
    cases u with
    | inl x => exact H.loopless.irrefl x
    | inr i => exact fun h => h rfl⟩

theorem main :
    ∀ (n p : ℕ), 0 < p →
      ∀ (H : SimpleGraph (Fin n)) (A B : Finset (Fin n)),
        Nonempty (simplicialExtension H A p ≃g simplicialExtension H B p) →
        ∃ e : H ≃g H, ∀ x, x ∈ A ↔ e x ∈ B := by
  sorry

end OMA.S_mo_485899
