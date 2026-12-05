import OMAReductions.R_oeis_a307792_R1_H1_R1

/-! `5 ∤ n`, but the tens digit of `T = n(n+1)/2`, fixed by `n % 200`, is `0` or `5`. -/

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R1.H2 := by
  intro u v w n hr h
  have h5 : ¬ 5 ∣ n := fun h5 => by
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right u (by norm_num)) (Nat.Coprime.pow_right v (by norm_num)))
      (Nat.Coprime.pow_right w (by norm_num))) h5
    norm_num at this
  clear_value n
  obtain ⟨q, r, hl, rfl⟩ : ∃ q r, r < 200 ∧ n = 200 * q + r :=
    ⟨n / 200, n % 200, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ _).symm⟩
  rw [show (200 * q + r) % 200 = r by omega] at hr
  have hd : 10 ≤ r * (r + 1) / 2 ∧ r * (r + 1) / 2 / 10 % 10 % 5 = 0 := by
    clear h h5 hl; revert r; decide +kernel
  have e : (200 * q + r) * (200 * q + r + 1) = 200 * (200 * q * q + 2 * q * r + q) + r * (r + 1) := by ring
  generalize (200 * q + r) * (200 * q + r + 1) = y at e h
  have hm := List.dvd_prod (show y / 2 / 10 % 10 ∈ Nat.digits 10 (y / 2) by
    rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega)]; simp)
  rw [h] at hm
  exact (h5 (dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hm)).elim
