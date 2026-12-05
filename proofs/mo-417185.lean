import OMAStatements.S_mo_417185
import Mathlib

open OMA.S_mo_417185

namespace OMA.P_mo_417185

private theorem exists_minimal_net {X : Type*} [MetricSpace X] [CompactSpace X]
    {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset X, IsNet r s ∧ ∀ t : Finset X, IsNet r t → s.card ≤ t.card := by
  classical
  obtain ⟨u, _, hfinite, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_univ (X := X)) hr
  have hnet : IsNet r hfinite.toFinset := by
    intro y
    have hy := hcover (Set.mem_univ y)
    simp only [Set.mem_iUnion, Metric.mem_ball] at hy
    obtain ⟨z, hz, hdist⟩ := hy
    exact ⟨z, hfinite.mem_toFinset.mpr hz, hdist⟩
  have hex : ∃ k : ℕ, ∃ s : Finset X, IsNet r s ∧ s.card = k :=
    ⟨_, hfinite.toFinset, hnet, rfl⟩
  obtain ⟨s, hs, hcard⟩ := Nat.find_spec hex
  refine ⟨s, hs, fun t ht => ?_⟩
  rw [hcard]
  exact Nat.find_min' hex ⟨t, ht, rfl⟩

private theorem coordinate_error {X : Type*} [MetricSpace X] (base x z y : X) :
    |distanceCoordinate base x z - distanceCoordinate base x y| ≤ 2 * dist y z := by
  have hx : |dist x z - dist x y| ≤ dist y z := by
    simpa only [dist_comm x, dist_comm z y] using abs_dist_sub_le z y x
  have hb : |dist y base - dist z base| ≤ dist y z := abs_dist_sub_le y z base
  unfold distanceCoordinate
  calc
    |dist x z - dist z base - (dist x y - dist y base)| =
        |(dist x z - dist x y) + (dist y base - dist z base)| := by ring_nf
    _ ≤ |dist x z - dist x y| + |dist y base - dist z base| := abs_add_le _ _
    _ ≤ 2 * dist y z := by linarith

end OMA.P_mo_417185

open OMA.P_mo_417185

theorem OMA.solution : type_of% @OMA.S_mo_417185.main := by
  intro X _ _ base
  classical
  let radius (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have radius_pos (n : ℕ) : 0 < radius n := by dsimp [radius]; positivity
  choose s hs hmin using fun n => exists_minimal_net (X := X) (radius_pos n)
  have hex (n : ℕ) (y : X) : ∃ z : ↥(s n : Set X), dist y (z : X) < radius n := by
    obtain ⟨z, hz, hdist⟩ := hs n y
    exact ⟨⟨z, hz⟩, hdist⟩
  let sample (n : ℕ) (y : X) : ↥(s n : Set X) :=
    if hy : y ∈ s n then ⟨y, hy⟩ else (hex n y).choose
  have hsample (n : ℕ) (y : X) : dist y (sample n y : X) < radius n := by
    by_cases hy : y ∈ s n
    · simpa [sample, hy] using radius_pos n
    · simpa only [sample, dif_neg hy] using (hex n y).choose_spec
  refine ⟨s, sample, hs, hmin, ?_, hsample, ?_⟩
  · intro n z
    have hz : (z : X) ∈ s n := z.property
    simp [sample, hz]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, fun n hn x y => ?_⟩
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hlarge : 2 / ε < (n + 1 : ℝ) := by linarith
  have hnpos : (0 : ℝ) < n + 1 := by positivity
  calc
    |distanceCoordinate base x (sample n y) - distanceCoordinate base x y|
        ≤ 2 * dist y (sample n y : X) := coordinate_error _ _ _ _
    _ < 2 * radius n := mul_lt_mul_of_pos_left (hsample n y) (by norm_num)
    _ = 2 / (n + 1 : ℝ) := by simp [radius, div_eq_mul_inv]
    _ < ε := by
      apply (div_lt_iff₀ hnpos).2
      simpa only [mul_comm] using (div_lt_iff₀ hε).1 hlarge
