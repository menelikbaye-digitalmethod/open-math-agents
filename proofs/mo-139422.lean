import OMAStatements.S_mo_139422

theorem OMA.solution : type_of% @OMA.S_mo_139422.main := by
  intro G R _ _ _ _ u hu
  classical
  let v : Rˣ := ∏ h, u h
  have hv : (v : R) = ∏ h, (u h : R) := by exact map_prod (Units.coeHom R) u Finset.univ
  refine ⟨LinearEquiv.smulOfUnit (M := R) v, ?_⟩
  intro g r
  change (v : R) * (g • r) = (u g : R) ^ Fintype.card G * (g • ((v : R) * r))
  have h : (v : R) = (u g : R) ^ Fintype.card G * (g • (v : R)) := by
    rw [hv]
    calc
      ∏ h, (u h : R) = ∏ h, (u (g * h) : R) :=
        (Equiv.prod_comp (Equiv.mulLeft g) (fun h => (u h : R))).symm
      _ = _ := by simp [hu, Finset.prod_mul_distrib, Finset.smul_prod']
  rw [smul_mul', ← mul_assoc, ← h]
