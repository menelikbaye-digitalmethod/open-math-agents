import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R2

namespace OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2_H2_R1

open EuclideanGeometry Finset
open scoped Classical

-- Projecting to the middle pair gives a simple graph. Cutting the x-order
-- into small consecutive blocks leaves few pairs internal to blocks.
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (V : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      (∀ q ∈ Q, q.2.1 ∈ V ∧ q.2.2.1 ∈ V ∧ q.2.1 0 < q.2.2.1 0) →
      Set.InjOn (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.2.1, q.2.2.1)) (Q : Set _) →
      ρ * (V.card : ℝ) ^ 2 ≤ Q.card →
      ∃ t : ℝ, δ * (V.card : ℝ) ^ 2 ≤
        ((Q.filter (fun q => q.2.1 0 < t ∧ t < q.2.2.1 0)).card : ℝ)

-- Every surviving four-point line has two specified points on each side
-- of a common vertical transversal.
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ (V : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)) (t : ℝ),
      N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      (∀ q ∈ Q, q.1 ∈ V ∧ q.2.1 ∈ V ∧ q.2.2.1 ∈ V ∧ q.2.2.2 ∈ V ∧
        q.1 0 < q.2.1 0 ∧ q.2.1 0 < t ∧ t < q.2.2.1 0 ∧ q.2.2.1 0 < q.2.2.2 0 ∧
        (∃ α : ℝ, 0 < α ∧ α < 1 ∧ q.2.1 = AffineMap.lineMap q.1 q.2.2.1 α) ∧
        (∃ β : ℝ, 0 < β ∧ β < 1 ∧ q.2.2.1 = AffineMap.lineMap q.2.1 q.2.2.2 β)) →
      (Q.card : ℝ) < δ * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2.H2 := by
  intro cut sparse ρ hρ _
  obtain ⟨δ, hδ, M, hM⟩ := cut ρ hρ
  obtain ⟨N, hN⟩ := sparse δ hδ
  refine ⟨max M N, ?_⟩
  intro V A B C D hsize hV hA hB hC hD _ _ _ _ _ _ _ _ _ _ Q hQ unique _ _ _ _
  by_contra! dense
  obtain ⟨t, ht⟩ := hM V Q ((le_max_left _ _).trans hsize) hV (by
    intro q hq
    obtain ⟨_, b, c, _, _, e, _⟩ := hQ q hq
    exact ⟨hB b, hC c, e⟩) (by
    intro q hq r hr eq
    change (q.2.1, q.2.2.1) = (r.2.1, r.2.2.1) at eq
    exact unique q hq r hr (Or.inr (Or.inr (Or.inr (Or.inl
      ((Prod.mk.injEq ..).mp eq)))))) dense
  apply (not_lt_of_ge ht)
  apply hN V _ t ((le_max_right _ _).trans hsize) hV
  intro q hq
  obtain ⟨hm, l, r⟩ := Finset.mem_filter.mp hq
  obtain ⟨a, b, c, d, ab, _, cd, _, α, β, _⟩ := hQ q hm
  exact ⟨hA a, hB b, hC c, hD d, ab, l, r, cd, α, β⟩

end OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2_H2_R1
