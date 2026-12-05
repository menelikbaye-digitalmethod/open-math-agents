import Mathlib

namespace OMA.S_mo_423039
open Set

/-- Title: Compact groupoid presentations for closed 2-orbifolds (or finite graphs of finite groups)?
Source: https://mathoverflow.net/questions/423039

Compact reduction of a proper étale groupoid with compact orbit space. The maps `s`
and `t` are its source and target and `q` is the open orbit quotient. Equality of
orbits is precisely the existence of an arrow. The reduction is the full subgroupoid
on `K`, with the subspace topologies. The last condition is local split essential
surjectivity of its inclusion (thus it presents the same topological stack). -/
theorem main : ∀ (O A Q : Type*) [TopologicalSpace O] [TopologicalSpace A]
    [TopologicalSpace Q] [LocallyCompactSpace O] [CompactSpace Q]
    (s t : A → O) (q : O → Q),
    IsLocalHomeomorph t → IsProperMap (fun a => (s a, t a)) →
    IsOpenMap q → Function.Surjective q →
    (∀ x y, q x = q y ↔ ∃ a, s a = x ∧ t a = y) →
    ∃ K : Set O, IsCompact K ∧ IsCompact {a : A | s a ∈ K ∧ t a ∈ K} ∧
      ∀ x : O, ∃ U : Set O, IsOpen U ∧ x ∈ U ∧
        ∃ σ : U → {a : A // s a ∈ K}, Continuous σ ∧ ∀ y : U, t (σ y).1 = y.1 := by sorry

end OMA.S_mo_423039
