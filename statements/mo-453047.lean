import Mathlib

/-!
# Is an infinite direct sum of quasi-coherent $\mathcal{O}_X$-modules quasi-coherent on a complex manifold?

Source: https://mathoverflow.net/questions/453047 (Zhaoting Wei, 18 August 2023)
Credit: @sobrien032

> My question is: for a complex manifold $X$ with $\mathcal{O}_X$  the sheaf of holomorphic functions, is an infinite direct sum of quasi-coherent $\mathcal{O}_X$-modules still quasi-coherent?

`main` states the affirmative answer.

* A complex manifold is a Hausdorff, second-countable space with a complex-analytic atlas
  modeled on a finite-dimensional complex vector space. The analytic regularity index is
  `ω` over `ℂ`. The dimension may be zero and the space may be disconnected.
* `holomorphicPredicate` is the local predicate of complex-analytic maps to `ℂ`.
  `holomorphicPresheaf` assigns to each open set the ring of these maps, with pointwise
  operations and restriction by precomposition. `holomorphicRing` is that sheaf of rings.
* `SheafOfModules.IsQuasicoherent` is Mathlib's local presentation condition. The
  restriction to each open of a covering is a cokernel of a map between coproducts of
  copies of the restricted structure sheaf. Both presentation index sets are arbitrary.
* The direct sum is the coproduct `∐ F` in the category of sheaves of modules. The indexing
  type `ι` is infinite and can have any cardinality in the chosen small universe `Type`.
  The underlying space and section types are taken in the same universe.
* The comparisons with arbitrary ringed spaces and schemes give background for the question.
-/

namespace OMA.S_mo_453047

open CategoryTheory TopologicalSpace Opposite Limits
open scoped ContDiff Manifold
noncomputable section
universe u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type u} [TopologicalSpace X] [ChartedSpace E X]

def holomorphicPredicate :
    TopCat.LocalPredicate (X := TopCat.of X) (fun _ ↦ ℂ) where
  pred {_} f := ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω f
  res i f h := h.comp (contMDiff_inclusion i.le)
  locality f h := by
    intro x
    obtain ⟨V, hx, i, hi⟩ := h x
    let P := contDiffWithinAt_localInvariantProp (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ)) ω
    have hh := (P.liftPropAt_iff_comp_inclusion (leOfHom i) f ⟨x, hx⟩).mpr (hi ⟨x, hx⟩)
    exact hh

def holomorphicPresheaf : TopCat.Presheaf RingCat.{u} (TopCat.of X) where
  obj U := RingCat.of (C^ω⟮𝓘(ℂ, E), (unop U : Opens X); 𝓘(ℂ), ℂ⟯)
  map i := RingCat.ofHom (ContMDiffMap.restrictRingHom 𝓘(ℂ, E) 𝓘(ℂ) ℂ i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

def holomorphicRing : CategoryTheory.Sheaf
    (Opens.grothendieckTopology (TopCat.of X)) RingCat.{u} where
  obj := holomorphicPresheaf
  property := by
    rw [CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (CategoryTheory.forget RingCat)]
    exact (TopCat.subsheafToTypes (holomorphicPredicate (E := E) (X := X))).property

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    (ι : Type) [Infinite ι] (F : ι → SheafOfModules.{0} (holomorphicRing (E := E) (X := X))),
    (∀ i, (F i).IsQuasicoherent) → (∐ F).IsQuasicoherent := by
  sorry

end

end OMA.S_mo_453047
