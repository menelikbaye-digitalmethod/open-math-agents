import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1

/-!
The separation premise quantifies over all affine subspaces, including the
whole plane. Two graph points with different first coordinates and a point
on the second graph violate that premise in the whole plane.
-/

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1.H2 := by
  intro r α β γ f₁ f₂ f₃ hr I _ _ _ _ _ _ _ _ _ _ hseparate _
  have hzero : 0 ∈ I := ⟨by linarith, hr⟩
  have hhalf : r/2 ∈ I := ⟨by linarith, by linarith⟩
  let p : ℝ² := !₂[0, α 0]
  let p' : ℝ² := !₂[r/2, α (r/2)]
  let q : ℝ² := !₂[0, β 0]
  have hne : p ≠ p' := by
    intro he
    have hx := congrArg (fun z : ℝ² => z 0) he
    change (0 : ℝ) = r/2 at hx
    linarith
  exact (hseparate ⊤ p p' q hne (by simp) (by simp) (by simp)
    0 hzero (r/2) hhalf 0 hzero (Or.inl ⟨rfl,rfl,Or.inl rfl⟩)).elim
