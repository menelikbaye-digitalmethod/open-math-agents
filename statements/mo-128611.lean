import Mathlib
/-! # Decompositions of representations of pro-p groups
https://mathoverflow.net/questions/128611
Pro-p is expressed by compactness, Hausdorffness, total disconnectedness,
and the condition that every finite continuous quotient is a p-group.
The partial direct sums are expressed by independence and submodule suprema.
-/
namespace OMA.S_mo_128611
 theorem main : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l → ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], (∀ (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q] (f : G →* Q), Continuous f → Function.Surjective f → IsPGroup p Q) → ∀ (H : ℕ → Subgroup G), H 0 = ⊤ → (∀ i, (H i).Normal) → (∀ i, H (i+1) < H i) → ∀ (V : Type) [AddCommGroup V] [Module (ℚ_[l]) V] [FiniteDimensional (ℚ_[l]) V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul (ℚ_[l]) V] (ρ : Representation (ℚ_[l]) G V), Continuous (fun x : G × V => ρ x.1 x.2) → ∃ W : ℕ → Submodule (ℚ_[l]) V, iSupIndep W ∧ iSup W = ⊤ ∧ (∀ i g v, v ∈ W i → ρ g v ∈ W i) ∧ ∀ r v, (∀ g ∈ H r, ρ g v = v) ↔ v ∈ ⨆ i : {i : ℕ // i ≤ r}, W i.val := by sorry
end OMA.S_mo_128611
