import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2

-- Reduction via affine Ceva concurrency.
-- H1 is Ceva's theorem in barycentric form: concurrent Cevians force Menelaus product 1.
-- H2 isolates the remaining non-concurrent generic triangles.

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2_H1_R1

def H1 : Prop :=
  ∀ x y z w w' w'' : ℝ², ¬ Collinear ℝ ({x, y, z} : Set ℝ²) →
  (∃ p : ℝ², p ∈ line[ℝ, x, w''] ∧ p ∈ line[ℝ, y, w'] ∧ p ∈ line[ℝ, z, w]) →
  ∀ a₁ a₂ a₃ : ℝ, w = a₁ • x + (1 - a₁) • y → z = a₂ • x + (1 - a₂) • w' →
  z = a₃ • w'' + (1 - a₃) • y → a₁ ≠ 0 → a₃ ≠ 1 →
  a₂ * (1 - a₁) / (a₁ * (1 - a₃)) = 1

def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
  (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
  (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
  line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
  (∀ e ∈ T₁,
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
  ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
  ∃ K : Finset ℝ, K.card ≤ k ∧ ∀ x y z w w' w'' : S,
  (x, y, w) ∈ T → (x, w', z) ∈ T → (w'', y, z) ∈ T →
  ¬ Collinear ℝ ({(x : ℝ²), (y : ℝ²), (z : ℝ²)} : Set ℝ²) →
  ¬ Collinear ℝ ({(w : ℝ²), (w' : ℝ²), (w'' : ℝ²)} : Set ℝ²) →
  ¬ (∃ p : ℝ², p ∈ line[ℝ, (x : ℝ²), (w'' : ℝ²)] ∧
    p ∈ line[ℝ, (y : ℝ²), (w' : ℝ²)] ∧ p ∈ line[ℝ, (z : ℝ²), (w : ℝ²)]) →
  ∀ a₁ a₂ a₃ : ℝ, (w : ℝ²) = a₁ • (x : ℝ²) + (1 - a₁) • (y : ℝ²) →
  (z : ℝ²) = a₂ • (x : ℝ²) + (1 - a₂) • (w' : ℝ²) →
  (z : ℝ²) = a₃ • (w'' : ℝ²) + (1 - a₃) • (y : ℝ²) →
  a₂ * (1 - a₁) / (a₁ * (1 - a₃)) ∈ K

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2.H1 := by
  intro h1 h2 η₀ hη₀
  obtain ⟨k, η, hη, N, hN⟩ := h2 η₀ hη₀
  refine ⟨k + 1, η, hη, N, ?_⟩
  intro S hS hnc T₁ hED hcard hinj hT₁ hc hdeg
  obtain ⟨T, hTsub, hTcard, K, hK, hKmem⟩ := hN S hS hnc T₁ hED hcard hinj hT₁ hc hdeg
  refine ⟨T, hTsub, hTcard, insert 1 K, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by omega)
  · intro x y z w w' w'' hw hw' hw'' hcol hcol2 a₁ a₂ a₃ hw1 hw2 hw3
    by_cases hconc : ∃ p : ℝ², p ∈ line[ℝ, (x : ℝ²), (w'' : ℝ²)] ∧
        p ∈ line[ℝ, (y : ℝ²), (w' : ℝ²)] ∧ p ∈ line[ℝ, (z : ℝ²), (w : ℝ²)]
    · have ha1 : a₁ ≠ 0 := by
        intro h
        have hwy : (w : ℝ²) = (y : ℝ²) := by
          rw [hw1, h]; simp
        exact (hT₁ _ (hTsub hw)).2.2.1 (Subtype.ext hwy.symm)
      have ha3 : a₃ ≠ 1 := by
        intro h
        have hzw : (z : ℝ²) = (w'' : ℝ²) := by
          rw [hw3, h]; simp
        exact (hT₁ _ (hTsub hw'')).2.1 (Subtype.ext hzw.symm)
      have hval := h1 _ _ _ _ _ _ hcol hconc a₁ a₂ a₃ hw1 hw2 hw3 ha1 ha3
      rw [hval]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (hKmem x y z w w' w'' hw hw' hw'' hcol hcol2 hconc a₁ a₂ a₃ hw1 hw2 hw3)

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2_H1_R1
