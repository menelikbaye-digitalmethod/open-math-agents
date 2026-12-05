import Mathlib

/-!
# Inverting an endomorphism of a locally compact abelian group

Source: https://mathoverflow.net/questions/374403
Credit: @harryxo

Given a locally compact Hausdorff abelian group and a continuous endomorphism,
the question asks for a universal map to a Hausdorff topological group with a
topological automorphism. The universal property is the continuous version of
the factorization property given for discrete groups in the question.

Formalization notes

* Abelian groups are written additively. Their homomorphisms are additive maps.
* The input endomorphism is continuous. The output automorphism and its inverse
  are continuous, which makes the automorphism a homeomorphism.
* The output group and all groups in the factorization property are Hausdorff
  topological abelian groups. Local compactness is assumed for the input.
* A morphism of pairs is a continuous homomorphism commuting with the specified
  endomorphisms. The unique factorization through the universal map determines
  the construction on morphisms.
-/

namespace OMA.S_mo_374403

universe u v

theorem main : ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    (φ : G →+ G), Continuous φ →
    ∃ (L : Type u) (group : AddCommGroup L) (topology : TopologicalSpace L),
      letI := group
      letI := topology
      IsTopologicalAddGroup L ∧ T2Space L ∧
      ∃ (σ : L ≃+ L) (ι : G →+ L),
        Continuous σ ∧ Continuous σ.symm ∧ Continuous ι ∧
        (∀ x, ι (φ x) = σ (ι x)) ∧
        ∀ (H : Type v) [AddCommGroup H] [TopologicalSpace H]
          [IsTopologicalAddGroup H] [T2Space H]
          (τ : H ≃+ H), Continuous τ → Continuous τ.symm →
          ∀ f : G →+ H, Continuous f → (∀ x, f (φ x) = τ (f x)) →
            ∃! g : L →+ H, Continuous g ∧
              (∀ x, g (ι x) = f x) ∧ (∀ x, g (σ x) = τ (g x)) := by
  sorry

end OMA.S_mo_374403
