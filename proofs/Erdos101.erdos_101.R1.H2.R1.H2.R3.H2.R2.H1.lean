import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R2
-- Credit: @davidtorcivia
-- Two distinct lines meet in at most one point, so every quadruple of Q has exactly one witness z.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2.H1 := by
  classical
  intro U V W Q
  let C : EuclideanSpace ℝ (Fin 2) →
      ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) → Prop :=
    fun z q => z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2]
  have hone : ∀ q ∈ Q, (W.filter (fun z => C z q)).card = 1 := by
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    obtain ⟨z, hzW, hC⟩ := hq'.2.2.2
    rw [Finset.card_eq_one]
    refine ⟨z, ?_⟩
    ext z'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hC'⟩
      by_contra hne
      apply hq'.2.2.1
      have e1 := affineSpan_pair_eq_of_mem_of_mem_of_ne hC'.2.2.2.2.1 hC.2.2.2.2.1 hne
      have e2 := affineSpan_pair_eq_of_mem_of_mem_of_ne hC'.2.2.2.2.2 hC.2.2.2.2.2 hne
      exact e1.symm.trans e2
    · rintro rfl
      exact ⟨hzW, hC⟩
  have key : ∑ z ∈ W, (Q.filter (fun q => C z q)).card = Q.card := by
    calc ∑ z ∈ W, (Q.filter (fun q => C z q)).card
        = ∑ q ∈ Q, (W.filter (fun z => C z q)).card := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
      _ = ∑ _q ∈ Q, 1 := Finset.sum_congr rfl hone
      _ = Q.card := by simp
  exact key.symm
