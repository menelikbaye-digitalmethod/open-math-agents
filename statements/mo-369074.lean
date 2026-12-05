import Mathlib
/-! # When every closed and connected subset is path connected
https://mathoverflow.net/questions/369074
-/
namespace OMA.S_mo_369074
open Set
universe u
theorem main : ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T0Space X],
    (∀ s : Set X, IsClosed s → IsConnected s → IsPathConnected s) ↔
    (∀ (F : Set X), IsClosed F → ∃ (D : Type u) (_ : TopologicalSpace D)
      (_ : TotallyDisconnectedSpace D) (f : C(F, D)), Function.Surjective f ∧
      ∀ d, IsPathConnected (Subtype.val '' (f ⁻¹' {d}))) := by sorry
end OMA.S_mo_369074
