import OMAStatements.S_mo_398568

/-!
As a subgroup of `SL(2, ℤ)`, `Γ(2)` contains `-1`, an element of order `2`, whereas a free
group is torsion free. (The free group of rank two is the image of `Γ(2)` in `PSL(2, ℤ)`.)
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398568.main) := by
  rintro ⟨e⟩
  have hmem : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ CongruenceSubgroup.Gamma 2 := by
    rw [CongruenceSubgroup.Gamma_mem]
    simp
  have hg2 : (⟨-1, hmem⟩ : CongruenceSubgroup.Gamma 2) ^ 2 = 1 := by
    apply Subtype.ext
    simp
  have hg1 : (⟨-1, hmem⟩ : CongruenceSubgroup.Gamma 2) ≠ 1 := by
    intro h
    have h' := congrArg (fun x : CongruenceSubgroup.Gamma 2 =>
      (x : Matrix.SpecialLinearGroup (Fin 2) ℤ) 0 0) h
    simp at h'
  have h3 : (e.symm ⟨-1, hmem⟩) ^ 2 = 1 := by
    rw [← map_pow, hg2, map_one]
  have h4 : e.symm ⟨-1, hmem⟩ = 1 := (pow_eq_one_iff_left (by norm_num)).mp h3
  apply hg1
  have h5 := congrArg e h4
  rwa [MulEquiv.apply_symm_apply, map_one] at h5
