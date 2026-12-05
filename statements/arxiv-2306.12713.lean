import Mathlib

/-!
# The Oberwolfach problem

Source: https://arxiv.org/abs/2306.12713
Credit: @petepp2

For a 2-regular graph `F` of order `v`, the Oberwolfach problem `OP(F)` asks whether `K_v` (`v`
odd), or `K_v` minus a perfect matching (`v` even), decomposes into edge-disjoint copies of `F`.
Posed by Ringel in 1967 and still open in general. The Oberwolfach conjecture states that `OP(F)`
is solvable except for the four known exceptions, with cycle types `[3,3]`, `[4,5]`, `[3,3,5]`
and `[3,3,3,3]`.

A 2-regular graph is a disjoint union of cycles; its cycle type is the multiset of the sizes of
its connected components. We state the conjecture for `v ≥ 3`.
-/

namespace OMA.S_arxiv_2306_12713

/-- The multiset of sizes of the connected components of `F`. -/
noncomputable def cycleType {v : ℕ} (F : SimpleGraph (Fin v)) : Multiset ℕ :=
  haveI := Fintype.ofFinite F.ConnectedComponent
  (Finset.univ : Finset F.ConnectedComponent).val.map fun c => c.supp.ncard

/-- arXiv 2306.12713 (Oberwolfach conjecture): every 2-regular `F` of order `v ≥ 3` outside the
four exceptions decomposes `K_v` (minus a perfect matching if `v` is even) into copies of `F`. -/
theorem main : ∀ (v : ℕ) (F : SimpleGraph (Fin v)), 3 ≤ v → (∀ x, (F.neighborSet x).ncard = 2) →
    cycleType F ∉ ({{3, 3}, {4, 5}, {3, 3, 5}, {3, 3, 3, 3}} : Set (Multiset ℕ)) →
    ∃ (M : SimpleGraph (Fin v)) (k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
      (v % 2 = 1 → M = ⊥) ∧ (v % 2 = 0 → ∀ x, (M.neighborSet x).ncard = 1) ∧
      (∀ i, Nonempty (F ≃g H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧
      (∀ i, Disjoint (H i) M) ∧ (⨆ i, H i) ⊔ M = ⊤ := by
  sorry

end OMA.S_arxiv_2306_12713
