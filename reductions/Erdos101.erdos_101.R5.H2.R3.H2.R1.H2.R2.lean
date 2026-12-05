import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R1

namespace OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1_H2_R2

open EuclideanGeometry
open scoped Classical Finset

/-- Peel vertices of degree below d. Deleting all vertices would remove fewer
than the initial number of edges, since there are at most two copies of V. -/
def H1 : Prop :=
  ∀ (V : Finset ℝ²) (E : Finset (ℝ² × ℝ²)) (d : ℝ),
    E ⊆ V ×ˢ V → 0 < d → 2 * V.card * d < E.card →
    ∃ A B : Finset ℝ², A.Nonempty ∧ B.Nonempty ∧
      (∀ x ∈ A, d ≤ ((B.filter (fun y => (x, y) ∈ E)).card : ℝ)) ∧
      (∀ y ∈ B, d ≤ ((A.filter (fun x => (x, y) ∈ E)).card : ℝ))

/-- A supported secant graph cannot have a nonempty bipartite subgraph
of linear minimum degree in the ordered focal configuration. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ q : Fin 4 → ℝ², q 0 = !₂[0, 0] → q 1 = !₂[1, 0] → q 2 = !₂[0, 1] →
      (q 3) 0 ≠ 0 → (q 3) 1 ≠ 0 → (q 3) 0 + (q 3) 1 ≠ 1 →
      (∀ i, q i ∈ V) →
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ ({q i, q j, q k} : Set ℝ²)) →
    ∀ (f : ℝ² →ₗ[ℝ] ℝ) (S : Fin 4 → Finset ℝ²) (j : Fin 4),
      (∀ i, S i ⊆ V) →
      (∀ i k, i < k → ∀ x ∈ S i, ∀ y ∈ S k, f x < f y) →
      (∀ p ∈ S j, (∀ a b, a ≠ b → p ∉ line[ℝ, q a, q b]) ∧
        ∀ a, line[ℝ, q a, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      (∀ a, Set.InjOn (fun p : ℝ² => line[ℝ, q a, p]) (S j : Set ℝ²)) →
      ∀ A B : Finset ℝ², A.Nonempty → B.Nonempty →
      let E := ((S 0) ×ˢ (S 3)).filter (fun e =>
        (∃ x ∈ S 1, x ∈ line[ℝ, e.1, e.2]) ∧
        (∃ y ∈ S 2, y ∈ line[ℝ, e.1, e.2]) ∧
        ∀ a, q a ∉ line[ℝ, e.1, e.2])
      ¬ ((∀ x ∈ A, η * V.card ≤ ((B.filter (fun y => (x, y) ∈ E)).card : ℝ)) ∧
         (∀ y ∈ B, η * V.card ≤ ((A.filter (fun x => (x, y) ∈ E)).card : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1.H2 := by
  classical
  intro peel exclude η hη
  obtain ⟨N, hN⟩ := exclude (η / 3) (by positivity)
  refine ⟨max 1 N, ?_⟩
  intro V hn hnc q h0 h1 h2 hx hy hxy hq ht f S j hs ho hw hi
  have hv : 0 < (V.card : ℝ) := by exact_mod_cast (show 0 < V.card by omega)
  by_contra! hd
  obtain ⟨A, B, ha, hb, hl, hr⟩ := peel V _ (η / 3 * V.card) (by
    intro e he
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    exact Finset.mem_product.mpr ⟨hs 0 hl, hs 3 hr⟩) (by positivity)
    (lt_of_lt_of_le (by nlinarith [mul_pos hη (sq_pos_of_pos hv)]) hd)
  exact hN V (by omega) hnc q h0 h1 h2 hx hy hxy hq ht f S j hs ho hw hi A B ha hb ⟨hl, hr⟩

end OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1_H2_R2
