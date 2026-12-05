import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R1.H2.R1.H1`

Extracts a `ℤ`-linearly independent family `f : Fin 1 → A` from `1 ≤ Module.finrank ℤ A` via
`exists_linearIndependent_of_le_finrank`, and verifies that `P := f 0` has infinite order since
`n • P = (n : ℤ) • P = 0` forces `(n : ℤ) = 0` by `Fintype.linearIndependent_iff`.
-/

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1_H2_R1.H1 := by
  intro A _ hrank
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hrank
  refine ⟨f 0, fun n hn hnp => ?_⟩
  have hsum : ∑ i : Fin 1, (fun _ : Fin 1 => (n : ℤ)) i • f i = 0 := by
    rw [Fin.sum_univ_one, natCast_zsmul]
    exact hnp
  have hz : (n : ℤ) = 0 := Fintype.linearIndependent_iff.mp hf (fun _ => (n : ℤ)) hsum 0
  exact hn (Int.natCast_eq_zero.mp hz)
