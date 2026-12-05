import Mathlib
/-! # Finding short linear combinations in abelian groups
https://mathoverflow.net/questions/289114

Explicit X3C reduction in the free abelian group on `3*q` coordinates. The generators are the input triples and the singleton basis, represented by incidence vectors. Each extra triple has a presentation relation equating it to the sum of its three basis elements. The target is the all-ones vector. This gives the exact-cover obstruction even in the torsion-free case. -/
namespace OMA.S_mo_289114
open Finset
theorem main : ∀ (q : ℕ) (T : Finset (Finset (Fin (3*q)))), (∀ t ∈ T, t.card = 3) →
 let G := T ∪ (univ.image (fun i : Fin (3*q) => ({i} : Finset _)))
 (∃ C ⊆ T, ∀ i : Fin (3*q), (C.filter (fun t => i ∈ t)).card = 1) ↔
 (∃ S ⊆ G, S.card ≤ q ∧ ∃ a : Finset (Fin (3*q)) → ℤ, ∀ i : Fin (3*q), (∑ t ∈ S, if i ∈ t then a t else 0) = 1) := by sorry
end OMA.S_mo_289114
