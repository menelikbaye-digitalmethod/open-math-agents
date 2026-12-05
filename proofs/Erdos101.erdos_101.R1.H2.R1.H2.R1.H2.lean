import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1.H2 := by
  intro r α β γ f g k hr
  dsimp only
  intro _ _ _ _ _ _ _ _ _ _ excluded _
  have h0 : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr⟩
  refine False.elim (excluded ⊤ _ _ _ ?_ (by simp) (by simp) (by simp)
    0 h0 (r/2) ⟨by linarith, by linarith⟩ 0 h0 (Or.inl ⟨rfl, rfl, Or.inl rfl⟩))
  intro he
  have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) he
  change 0 = r / 2 at hx
  linarith
