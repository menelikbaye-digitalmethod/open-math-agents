import Mathlib

/-!
# Whitehead's asphericity conjecture for subpresentations

Source: https://mathoverflow.net/questions/265770

The question discusses the relation-module formulation. For a presentation with free
group F and relator set R, put N equal to the normal closure of R and G equal to F/N.
The presentation is aspherical exactly when the conjugate relators indexed by
G × R form a free abelian basis of the abelianization of N. Changing a coset
representative conjugates by an element of N and leaves its class unchanged.
The conjugate classes generate the abelianization of N, so injectivity of the
canonical map is equivalent to the claimed basis property.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_265770

universe u

/-- The map sending each coset and relator to the corresponding conjugate class in N/[N,N]. -/
noncomputable def relationMap {X : Type u} (R : Set (FreeGroup X)) :
    FreeAbelianGroup (PresentedGroup R × R) →+
      Additive (Abelianization ↥(Subgroup.normalClosure R)) :=
  FreeAbelianGroup.lift fun (g, r) =>
    let w := Classical.choose (PresentedGroup.mk_surjective R g)
    Additive.ofMul (Abelianization.of
      ⟨w * r.val * w⁻¹, Subgroup.normalClosure_normal.conj_mem r.val
        (Subgroup.subset_normalClosure r.property) w⟩)

/-- An aspherical presentation stays aspherical when any subset of its relators is retained. -/
theorem main :
    ∀ (X : Type u) (R S : Set (FreeGroup X)), S ⊆ R →
      Function.Injective (relationMap R) → Function.Injective (relationMap S) := by
  sorry

end OMA.S_mo_265770
