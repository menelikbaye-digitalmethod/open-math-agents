import Mathlib

/-!
# A nullhomotopic inclusion of finite two-dimensional CW complexes

Source: https://mathoverflow.net/questions/355828 (the request for finite examples).
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The smaller complex is a CW subcomplex of the larger one. Nontriviality of its
second homotopy group is tested at a basepoint in that subcomplex.
-/

namespace OMA.S_mo_355828

open Topology

theorem main : ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
    (_ : CWComplex (Set.univ : Set X)),
    CWComplex.Finite (Set.univ : Set X) ∧
    (∀ n : ℕ, 2 < n → IsEmpty (Topology.CWComplex.cell (Set.univ : Set X) n)) ∧
    ∃ (A : CWComplex.Subcomplex (Set.univ : Set X)) (a : (A : Set X)),
      Nontrivial (HomotopyGroup (Fin 2) (A : Set X) a) ∧
      ContinuousMap.Nullhomotopic
        (⟨Subtype.val, continuous_subtype_val⟩ : C((A : Set X), X)) := by
  sorry

end OMA.S_mo_355828
