import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1

/-! Packing and deletion for configurations with ratios outside a finite palette. -/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2
open EuclideanGeometry
open scoped Classical

/-- A maximal packing of forbidden triples yields a deletion set with at most
three elements per packed member. -/
def H1 : Prop :=
  ∀ (V I : Type) [DecidableEq V] [Fintype I] (U : Finset V)
    (edges : I → Finset V) (bad : I → Prop),
    (∀ i, (edges i).Nonempty) → (∀ i, (edges i).card ≤ 3) →
    (∀ P : Finset I, (∀ i ∈ P, edges i ⊆ U ∧ bad i) →
      (P : Set I).Pairwise (fun i j => Disjoint (edges i) (edges j)) →
      6 * P.card ≤ U.card) →
    ∃ T ⊆ U, U.card ≤ 2 * T.card ∧ ∀ i, edges i ⊆ T → ¬ bad i

/-- On a dense subfamily, out-of-palette configurations cannot pack
even one triple-disjoint witness per six records. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ E : Finset (S × S × S), δ * (S.card : ℝ) ^ 2 ≤ E.card →
      (E : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ E, (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0 ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ p ∈ ({Prod.fst, fun e => e.2.1, fun e => e.2.2} : Finset ((S × S × S) → S)),
        ∀ e ∈ E, (δ / 3) * S.card ≤ ((E.filter fun f => p f = p e).card : ℝ)) →
      ∃ U ⊆ E, η * (S.card : ℝ) ^ 2 ≤ U.card ∧
        let t := fun x y z : S => ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0)
        let ratio := fun f : Fin 6 → S =>
          (1 - t (f 0) (f 4) (f 2)) *
          (t (f 0) (f 1) (f 3) / (1 - t (f 0) (f 1) (f 3))) / t (f 5) (f 1) (f 2)
        ∃ C : Finset ℝ, C.card ≤ k ∧
          let edges := fun f : Fin 6 → S =>
            ({(f 0, f 1, f 3), (f 0, f 4, f 2), (f 5, f 1, f 2)} : Finset (S × S × S))
          ∀ P : Finset (Fin 6 → S), (∀ f ∈ P, edges f ⊆ U ∧ ratio f ∉ C) →
            (P : Set (Fin 6 → S)).Pairwise (fun f g => Disjoint (edges f) (edges g)) →
            6 * P.card ≤ U.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1.H2 := by
  intro deletion packing δ hδ
  obtain ⟨k, η, hη, N, hN⟩ := packing δ hδ
  refine ⟨k, η / 2, by positivity, N, ?_⟩
  intro S hS h5 E hd hi hl hm
  obtain ⟨U, hUE, hU, C, hC, hp⟩ := hN S hS h5 E hd hi hl hm
  let edges (f : Fin 6 → S) : Finset (S × S × S) :=
    {(f 0, f 1, f 3), (f 0, f 4, f 2), (f 5, f 1, f 2)}
  let t := fun x y z : S => ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0)
  let r := fun f : Fin 6 → S =>
    (1 - t (f 0) (f 4) (f 2)) *
      (t (f 0) (f 1) (f 3) / (1 - t (f 0) (f 1) (f 3))) / t (f 5) (f 1) (f 2)
  have size (f : Fin 6 → S) : (edges f).card ≤ 3 := by
    unfold edges
    exact le_trans (Finset.card_insert_le _ _) (by
      have h := Finset.card_insert_le (f 0, f 4, f 2) ({(f 5, f 1, f 2)} : Finset (S × S × S))
      simp only [Finset.card_singleton] at h
      omega)
  obtain ⟨T, hTU, hsize, good⟩ := deletion _ _ U edges (fun f => r f ∉ C)
    (fun f => ⟨_, Finset.mem_insert_self _ _⟩) size hp
  have hcast : (U.card : ℝ) ≤ 2 * (T.card : ℝ) := by exact_mod_cast hsize
  refine ⟨T, hTU.trans hUE, by linarith, C, hC, ∅, by simp, ?_⟩
  intro f h₁ h₂ h₃
  exact Or.inl (Classical.not_not.mp (good f (by intro e he; simp only [edges, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl <;> assumption)))

end OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2
