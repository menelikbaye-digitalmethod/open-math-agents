import OMAStatements.S_oeis_a302864

open OMA.S_oeis_a302864 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a302864.main := fun n => by
  classical
  set D := digits 10 (2 ^ n)
  set m := ofDigits 10 D.reverse
  have h0 : 2 ^ n % 10 ≠ 0 := fun h => by
    have := prime_five.dvd_of_dvd_pow ((by norm_num : 5 ∣ 10).trans (dvd_of_mod_eq_zero h)); omega
  have hD : D = 2 ^ n % 10 :: digits 10 (2 ^ n / 10) := digits_def' (by norm_num) (by positivity)
  have hm : digits 10 m = D.reverse := digits_ofDigits _ (by norm_num) _
    (fun x hx => digits_lt_base (by norm_num) (List.mem_reverse.1 hx)) (by simp [hD, h0])
  have h2 : 2 ^ (n + 1) ∣ 10 ^ (D.length + (n + 1)) :=
    (pow_dvd_pow 2 (by omega)).trans (pow_dvd_pow_of_dvd (by norm_num) _)
  have hP := digits_append_zeroes_append_digits (b := 10) (n := 2 ^ n) (k := n + 1) (by norm_num)
    (show 0 < m by grind [digits_zero])
  rw [hm] at hP
  have : ∃ p, Good n p := ⟨2 ^ n + 10 ^ (D.length + (n + 1)) * m, by positivity, by rw [IsPal, ← hP]; simp [D],
    dvd_add dvd_rfl (((pow_dvd_pow 2 (by omega)).trans h2).mul_right _),
    fun h => by have := (Nat.pow_dvd_pow_iff_le_right one_lt_two).1 ((Nat.dvd_add_left (h2.mul_right _)).1 h); omega⟩
  unfold a; rw [dif_pos this]; exact (Nat.find_spec this).1
