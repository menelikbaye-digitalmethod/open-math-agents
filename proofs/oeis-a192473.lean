import OMAStatements.S_oeis_a192473

/- The characteristic polynomial of the claimed recurrence vanishes at both X and X²
modulo X²-X-1. One polynomial divisibility certificate therefore handles every index. -/

open Polynomial OMA.S_oeis_a192473 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192473.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  let m : ℤ[X] := X ^ 2 - X - 1
  have hm : m.Monic := by
    dsimp [m]; rw [sub_sub]
    exact (monic_X_pow 2).sub_of_left (by compute_degree!)
  have hd : m.degree = 2 := by
    dsimp [m]
    rw [sub_sub, degree_sub_eq_left_of_degree_lt] <;> compute_degree!
  let F := p (k + 5) - (4 : ℤ) • p (k + 4) +
    (3 : ℤ) • p (k + 3) + (2 : ℤ) • p (k + 2) - p (k + 1) - 1
  have hF : m ∣ F := by
    refine ⟨X ^ (k + 1) * (X ^ 2 - 3 * X + 1) +
      X ^ (2 * k + 4) * (X ^ 4 - X ^ 2 - 1) * (X ^ 2 + X - 1), ?_⟩
    dsimp [F, p, m]
    simp only [smul_eq_C_mul, map_ofNat]
    rw [show 2 * (k + 5) + 2 = 2 * k + 4 + 8 by omega,
      show 2 * (k + 4) + 2 = 2 * k + 4 + 6 by omega,
      show 2 * (k + 3) + 2 = 2 * k + 4 + 4 by omega,
      show 2 * (k + 2) + 2 = 2 * k + 4 + 2 by omega,
      show 2 * (k + 1) + 2 = 2 * k + 4 by omega]
    ring
  have h1 : (1 : ℤ[X]) %ₘ m = 1 := by
    rw [modByMonic_eq_self_iff hm, degree_one, hd]; decide
  have h := congrArg (fun g : ℤ[X] => g.coeff 1) ((mem_ker_modByMonic hm).mpr hF)
  simp only [F, map_add, map_sub, map_smul, modByMonicHom_apply,
    h1, coeff_add, coeff_sub, coeff_smul, smul_eq_mul, coeff_one, coeff_zero] at h
  change a (k + 5) - 4 * a (k + 4) + 3 * a (k + 3) +
    2 * a (k + 2) - a (k + 1) - 0 = 0 at h
  simpa using (show a (k + 5) = 4 * a (k + 4) - 3 * a (k + 3) -
    2 * a (k + 2) + a (k + 1) by linarith)
