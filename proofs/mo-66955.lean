import OMAStatements.S_mo_66955

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_66955.main) := by
  intro h
  obtain ⟨m, hm, k, g, hg, heq⟩ := h 1 1 (X 0 ^ 2) (isHomogeneous_X_pow 0 2) (by
    intro x hx
    rw [Fin.sum_univ_one] at hx
    simp [hx])
  have vanish {f : MvPolynomial (Fin 1) ℝ} {r : ℕ}
      (hom : f.IsHomogeneous r) (hr : r ≠ 0) (hd : pderiv 0 f = 0) : f = 0 := by
    simpa [Fin.sum_univ_one, hd, nsmul_eq_mul, mul_eq_zero, hr] using hom.sum_X_mul_pderiv.symm
  have gz (j : Fin k) : g j = 0 :=
    vanish (hg j).1 (by omega)
      (vanish (hg j).1.pderiv (by omega) (by simpa [Fin.sum_univ_one] using (hg j).2))
  simpa [Fin.sum_univ_one, map_sum, gz] using congrArg (eval (fun _ : Fin 1 => (1 : ℝ))) heq
