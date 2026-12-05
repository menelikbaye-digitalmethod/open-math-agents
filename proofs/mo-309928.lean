import OMAStatements.S_mo_309928
import Mathlib

namespace OMA.P309928

open Metric

universe u

theorem key (X : Type u) [MetricSpace X] [CompactSpace X] (T : X → X)
    (p : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x : X, ∃ n a : ℕ, n ≤ N ∧ n ≠ 0 ∧ a ≤ p * (N - n) ∧
      dist (T^[a + p * n] x) (T^[a] x) < ε := by
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := X)).elim_nhds_subcover
    (fun y => ball y (ε / 2)) (fun y _ => ball_mem_nhds y (half_pos hε))
  refine ⟨t.card, fun x => ?_⟩
  have hc : ∀ i : ℕ, ∃ c ∈ t, T^[i * p] x ∈ ball c (ε / 2) := by
    intro i
    have := ht (Set.mem_univ (T^[i * p] x))
    simpa using this
  choose f hft hfb using hc
  have hmap : Set.MapsTo f (Finset.range (t.card + 1) : Set ℕ) (t : Set X) :=
    fun i _ => hft i
  obtain ⟨i, hi, j, hj, hij, hfij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) hmap
  simp only [Finset.mem_range] at hi hj
  have main_step : ∀ i j : ℕ, i < j → j < t.card + 1 → f i = f j →
      ∃ n a : ℕ, n ≤ t.card ∧ n ≠ 0 ∧ a ≤ p * (t.card - n) ∧
        dist (T^[a + p * n] x) (T^[a] x) < ε := by
    intro i j hlt hj hf
    refine ⟨j - i, i * p, by omega, by omega, ?_, ?_⟩
    · rw [mul_comm i p]
      exact Nat.mul_le_mul_left p (by omega)
    · have he : i * p + p * (j - i) = j * p := by
        rw [mul_comm p (j - i), ← add_mul]
        congr 1
        omega
      rw [he]
      have h1 := hfb j
      have h2 := hfb i
      rw [mem_ball] at h1 h2
      rw [hf] at h2
      calc dist (T^[j * p] x) (T^[i * p] x)
          ≤ dist (T^[j * p] x) (f j) + dist (T^[i * p] x) (f j) := dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
  rcases lt_or_gt_of_ne hij with h | h
  · exact main_step i j h hj hfij
  · exact main_step j i h hi hfij.symm

end OMA.P309928

theorem OMA.solution : type_of% @OMA.S_mo_309928.main := by
  intro X _ _ T _ p ε hε
  exact OMA.P309928.key X T p ε hε
