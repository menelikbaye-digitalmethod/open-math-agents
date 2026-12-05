import Mathlib

/-! # Duals of locally finite chains and compactly supported cochains
https://mathoverflow.net/questions/269603

We test both proposed dualities on totally disconnected spaces in degree zero.
Here singular zero-simplices are points; every positive-degree simplex is constant
(its domain is connected), hence degenerate. Thus the normalized complexes and
also their algebraic duals are concentrated in degree zero. Non-isomorphism of
the indicated modules then also obstructs a quasi-isomorphism (degree-zero
homology). Cochains on finite chains are written in point coordinates.
-/
namespace OMA.S_mo_269603
abbrev F := ZMod 2

def lf (X : Type) [TopologicalSpace X] : Submodule F (X → F) where
  carrier := {a | ∀ x : X, ∃ U ∈ nhds x, Set.Finite (U ∩ Function.support a)}
  zero_mem' := by intro x; exact ⟨Set.univ,Filter.univ_mem,by simp⟩
  add_mem' := by
    intro a b ha hb x
    obtain ⟨U,hU,hf⟩ := ha x
    obtain ⟨V,hV,hg⟩ := hb x
    refine ⟨U ∩ V, Filter.inter_mem hU hV, (hf.union hg).subset ?_⟩
    intro i hi
    by_cases h : a i = 0
    · right; exact ⟨hi.1.2, fun hb => hi.2 (by simp [Pi.add_apply,h,hb])⟩
    · exact Or.inl ⟨hi.1.1,h⟩
  smul_mem' := by
    intro c a ha x
    obtain ⟨U,hU,hf⟩ := ha x
    exact ⟨U,hU,hf.subset fun i hi => ⟨hi.1,fun h => hi.2 (by simp [Pi.smul_apply,h])⟩⟩

def cc (X : Type) [TopologicalSpace X] : Submodule F (X → F) where
  carrier := {a | ∃ K : Set X, IsCompact K ∧ Function.support a ⊆ K}
  zero_mem' := by exact ⟨∅,isCompact_empty,by simp⟩
  add_mem' := by
    rintro a b ⟨K,hK,ha⟩ ⟨L,hL,hb⟩
    refine ⟨K ∪ L,hK.union hL,?_⟩
    intro i hi
    by_cases h : a i = 0
    · exact Or.inr (hb (fun h' => hi (by simp [Pi.add_apply,h,h'])))
    · exact Or.inl (ha h)
  smul_mem' := by
    rintro c a ⟨K,hK,ha⟩
    exact ⟨K,hK,fun i hi => ha (fun h => hi (by simp [Pi.smul_apply,h]))⟩

abbrev NiceFailure (reverse : Bool) := ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : LocallyCompactSpace X) (_ : SecondCountableTopology X) (_ : TotallyDisconnectedSpace X), Infinite X ∧ (if reverse then IsEmpty (lf X ≃ₗ[F] (cc X →ₗ[F] F)) else IsEmpty (cc X ≃ₗ[F] (lf X →ₗ[F] F)))

theorem main : NiceFailure false ∧ NiceFailure true := by sorry
end OMA.S_mo_269603
