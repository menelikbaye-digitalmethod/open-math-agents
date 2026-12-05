import OMAReductions.R_oeis_a307792_R1_H2_R1

/-! `4 ∤ n`, but digit 1 of `T = n(n+1)/2`, fixed by `n % 200`, is `0`, `4` or `8`. -/

theorem OMA.solution : OMA.R_oeis_a307792_R1_H2_R1.H2 := by
  intro i u v w n hr h
  have h4 : ¬ 4 ∣ n := fun h4 => by
    have h4 := Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_right w (by norm_num)) h4
    have h4 := Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_right (v + 1) (by norm_num)) h4
    have h4 := Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_right u (by norm_num)) h4
    fin_cases i <;> norm_num at h4
  clear_value n
  obtain ⟨q, r, hl, rfl⟩ : ∃ q r, r < 200 ∧ n = 200 * q + r :=
    ⟨n / 200, n % 200, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ _).symm⟩
  rw [show (200 * q + r) % 200 = r by omega] at hr
  have hd : 10 ≤ r * (r + 1) / 2 ∧ r * (r + 1) / 2 / 10 % 10 % 4 = 0 := by
    clear h h4 hl; revert r; decide +kernel
  have e : (200 * q + r) * (200 * q + r + 1) =
      200 * (200 * q * q + 2 * q * r + q) + r * (r + 1) := by ring
  generalize (200 * q + r) * (200 * q + r + 1) = y at e h
  have hm := List.dvd_prod (show y / 2 / 10 % 10 ∈ Nat.digits 10 (y / 2) by
    rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega)]; simp)
  rw [h] at hm
  exact (h4 (dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hm)).elim
