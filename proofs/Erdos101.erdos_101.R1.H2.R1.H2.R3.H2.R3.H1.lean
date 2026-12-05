import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R3.H1
-- Credit: @trnorga

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H1 := by
  classical
  intro η hη n U V W hW Q hQ
  by_contra! H
  set F : ℝ² → Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) := fun z₀ => Q.filter (fun q =>
      z₀ ≠ q.1.1 ∧ z₀ ≠ q.2.1 ∧ z₀ ≠ q.1.2 ∧ z₀ ≠ q.2.2 ∧
      z₀ ∈ line[ℝ, q.1.1, q.2.1] ∧ z₀ ∈ line[ℝ, q.1.2, q.2.2]) with hF
  have hsub : Q ⊆ W.biUnion F := by
    intro q hq
    have hq' := hq
    simp only [Q, Finset.mem_filter] at hq'
    obtain ⟨-, -, -, -, z, hz, h⟩ := hq'
    exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨hq, h⟩⟩
  have h1 : (Q.card : ℝ) ≤ ∑ z ∈ W, ((F z).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ z ∈ W, ((F z).card : ℝ) ≤ ∑ z ∈ W, η * (n : ℝ) ^ 2 := Finset.sum_le_sum H
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : (W.card : ℝ) ≤ n := by exact_mod_cast hW
  have h4 : (W.card : ℝ) * (η * (n : ℝ) ^ 2) ≤ n * (η * (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  nlinarith
