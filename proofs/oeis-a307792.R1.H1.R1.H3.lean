import OMAReductions.R_oeis_a307792_R1_H1_R1

/-! `5 ∤ n`, but the hundreds digit of `T = n(n+1)/2`, fixed by `n % 2000`, is `0` or `5`. -/

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R1.H3 := by
  intro u v w n hr h
  have h5 : ¬ 5 ∣ n := fun h5 => by
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right u (by norm_num)) (Nat.Coprime.pow_right v (by norm_num)))
      (Nat.Coprime.pow_right w (by norm_num))) h5
    norm_num at this
  clear_value n
  obtain ⟨q, r, hl, rfl⟩ : ∃ q r, r < 2000 ∧ n = 2000 * q + r :=
    ⟨n / 2000, n % 2000, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ _).symm⟩
  rw [show (2000 * q + r) % 2000 = r by omega] at hr
  have hd : 100 ≤ r * (r + 1) / 2 ∧ r * (r + 1) / 2 / 100 % 10 % 5 = 0 := by
    clear h h5 hl; revert r; decide +kernel
  have e : (2000 * q + r) * (2000 * q + r + 1) =
      2000 * (2000 * q * q + 2 * q * r + q) + r * (r + 1) := by ring
  generalize (2000 * q + r) * (2000 * q + r + 1) = y at e h
  have hm := List.dvd_prod (show y / 2 / 10 / 10 % 10 ∈ Nat.digits 10 (y / 2) by
    rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega),
      Nat.digits_def' (by norm_num) (by omega)]; simp)
  rw [h] at hm
  exact (h5 (dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hm)).elim
