import OMAReductions.R_Erdos242_erdos_242_R1

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1.H2 := by
  intro n _ _
  rcases (by omega : n%2=0 ∨ n%3=0 ∨ n%3=2 ∨ n%4=3 ∨ n%8=5) with h|h|h|h|h
  obtain ⟨k,rfl⟩ : ∃ k, n=2*k+4 := ⟨n/2-2, by omega⟩
  exists k+2, k+3, (k+2)*(k+3)
  rotate_left
  obtain ⟨k,rfl⟩ : ∃ k, n=3*k+3 := ⟨n/3-1, by omega⟩
  exists k+1, 4*k+4, 12*k+12
  rotate_left
  obtain ⟨k,rfl⟩ : ∃ k, n=3*k+5 := ⟨n/3-1, by omega⟩
  exists k+2, 3*k+5, (3*k+5)*(k+2)
  rotate_left
  obtain ⟨k,rfl⟩ : ∃ k, n=4*k+3 := ⟨n/4, by omega⟩
  exists k+1, (4*k+3)*(k+1)+1, (4*k+3)*(k+1)*((4*k+3)*(k+1)+1)
  rotate_left
  obtain ⟨k,rfl⟩ : ∃ k, n=8*k+5 := ⟨n/8, by omega⟩
  exists 2*k+2, (8*k+5)*(k+1), 2*((8*k+5)*(k+1))
  all_goals refine ⟨by omega, by nlinarith, by nlinarith [sq_nonneg (k*k)], ?_⟩; push_cast; field_simp; ring
