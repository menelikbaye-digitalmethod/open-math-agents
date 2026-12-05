import OMAStatements.S_mse_5109464

open OMA.S_mse_5109464

set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mse_5109464.main := by
  intro t
  have ht : t^2+1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold onCurve parameter
    dsimp
    generalize eB : t^2+1 = B at ht ⊢
    generalize eA : t^2+2*t-1 = A at h ⊢
    field_simp [ht,h]
    subst B
    subst A
    ring
  · intro h
    have hd : t-1 ≠ 0 := sub_ne_zero.mpr h
    unfold onCurve parameter
    dsimp
    field_simp [ht,hd]
    ring
  · intro h₀ h₁
    have hd : t+1 ≠ 0 := by intro hz; apply h₁; linarith
    have he : 1+t ≠ 0 := by intro hz; apply h₁; linarith
    unfold onCurve parameter
    dsimp
    field_simp [ht,h₀,hd,he]
    ring