import Mathlib

/-! # Behavior of the period map at the boundary of the Teichmuller space
https://mathoverflow.net/questions/416286

For arbitrary compact Hausdorff compactifications of source and target, the
closure of the graph gives a compactification on which the map extends by the
second projection. This answers the “some compactifications” alternative;
it does not claim extension to a prescribed Thurston compactification. -/
namespace OMA.S_mo_416286
open Set Topology
theorem main : ∀ {X Y A B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace B] [CompactSpace B] [T2Space B],
    ∀ (f : X → Y), Continuous f → (i : X → A) → (j : Y → B) →
    IsEmbedding i → DenseRange i → IsEmbedding j → DenseRange j →
    ∃ K : Set (A × B), IsCompact K ∧
      ∃ e : X → K, IsEmbedding e ∧ DenseRange e ∧
        Continuous (fun z : K => z.1.1) ∧ Function.Surjective (fun z : K => z.1.1) ∧
        Continuous (fun z : K => z.1.2) ∧
        (∀ x, (e x).1.1 = i x ∧ (e x).1.2 = j (f x)) := by sorry
end OMA.S_mo_416286
