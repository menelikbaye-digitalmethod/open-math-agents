import OMAReductions.R_Erdos101_erdos_101_R19_H2_R3

namespace OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R2

open EuclideanGeometry
open scoped Classical Finset

-- A dense family surviving pair removal would have linearly many
-- completions of each of its occupied pairs in all three directions.
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ A B C : Finset ℝ²,
    let n := A.card + B.card + C.card
    N ≤ n → Disjoint A B → Disjoint A C → Disjoint B C →
    NonCollinearFor 5 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) →
    let T := (A ×ˢ B ×ˢ C).filter (fun t =>
                (t.2.1 0 - t.1 0) * (t.2.2 1 - t.1 1) - (t.2.1 1 - t.1 1) * (t.2.2 0 - t.1 0) ≠ 0 ∧
        line[ℝ, t.1, t.2.1] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
        line[ℝ, t.2.1, t.2.2] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
        line[ℝ, t.2.2, t.1] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
        line[ℝ, t.1, t.2.1] ≠ line[ℝ, t.2.1, t.2.2] ∧
        line[ℝ, t.2.1, t.2.2] ≠ line[ℝ, t.2.2, t.1] ∧
        line[ℝ, t.2.2, t.1] ≠ line[ℝ, t.1, t.2.1])
    ∃ d : ℕ, (d : ℝ) < ε * n ∧
      ∀ F ⊆ T, F.Nonempty → ∃ t ∈ F,
        (F.filter (fun u => u.1 = t.1 ∧ u.2.1 = t.2.1)).card ≤ d ∨
        (F.filter (fun u => u.2.1 = t.2.1 ∧ u.2.2 = t.2.2)).card ≤ d ∨
        (F.filter (fun u => u.2.2 = t.2.2 ∧ u.1 = t.1)).card ≤ d

-- Removing the entire fiber of a chosen pair charges that pair only once.
def H2 : Prop :=
  ∀ (A B C : Finset ℝ²) (T : Finset (ℝ² × ℝ² × ℝ²)) (d : ℕ),
    T ⊆ A ×ˢ B ×ˢ C →
    (∀ F ⊆ T, F.Nonempty → ∃ t ∈ F,
        (F.filter (fun u => u.1 = t.1 ∧ u.2.1 = t.2.1)).card ≤ d ∨
        (F.filter (fun u => u.2.1 = t.2.1 ∧ u.2.2 = t.2.2)).card ≤ d ∨
        (F.filter (fun u => u.2.2 = t.2.2 ∧ u.1 = t.1)).card ≤ d) →
    T.card ≤ d * (A.card + B.card + C.card) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19_H2_R3.H2 := by
  intro geom count c hc _
  obtain ⟨N, hN⟩ := geom ((2 / 9) * c) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro A B C hn hab hac hbc h5
  obtain ⟨d, hd, hpeel⟩ := hN A B C (le_trans (le_max_left _ _) hn) hab hac hbc h5
  have hcount := count A B C _ d (Finset.filter_subset _ _) hpeel
  let n := A.card + B.card + C.card
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
  have hbound : (d : ℝ) * (n : ℝ) ^ 2 < (2 / 9) * c * (n : ℝ) ^ 3 := by
    calc
      _ < ((2 / 9) * c * (n : ℝ)) * (n : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right hd (by positivity)
      _ = _ := by ring
  apply lt_of_le_of_lt _ hbound
  exact_mod_cast hcount

end OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R2
