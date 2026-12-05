import Mathlib

/-!
# Fundamental groups of equivalent Galois categories

Source: https://mathoverflow.net/questions/419873
Credit: @futurum-dev

Can equivalent Galois categories have non-isomorphic fundamental groups? The
questioner specifies that the equivalence respects the fibre functors, and
proposes finite étale schemes over ℚ versus finite continuous Γℚ-sets as
a counterexample. The answer is no. The natural isomorphism of fibre functors
induces a topological group isomorphism of their automorphism groups.
The completion relevant to continuous actions uses open normal subgroups.
For Γℚ the canonical map to this inverse limit is already an isomorphism.
-/

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace OMA.S_mo_419873

universe u v w u' v'

/-- The absolute Galois group with its Krull topology in characteristic zero. -/
noncomputable def absoluteGroup (K : Type*) [Field K] [CharZero K] : ProfiniteGrp := by
  letI : _root_.IsGalois K (AlgebraicClosure K) :=
    { to_isSeparable := inferInstance, to_normal := IsAlgClosure.normal _ _ }
  exact InfiniteGalois.profiniteGalGrp K (AlgebraicClosure K)

theorem main :
    (∀ (C : Type u) (D : Type u') [Category.{v} C] [Category.{v'} D]
      [GaloisCategory C] [GaloisCategory D] (F : C ⥤ FintypeCat.{w})
      (G : D ⥤ FintypeCat.{w}) [FiberFunctor F] [FiberFunctor G]
      (e : C ≌ D) (_ : e.functor ⋙ G ≅ F), Nonempty (Aut G ≃ₜ* Aut F)) ∧
    IsIso (ProfiniteGrp.toLimit (absoluteGroup ℚ)) := by
  sorry

end OMA.S_mo_419873
