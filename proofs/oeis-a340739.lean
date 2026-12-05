import OMAStatements.S_oeis_a340739

namespace OMA.S_oeis_a340739

lemma x_mod4 (n : ℕ) (hn : 1 ≤ n) : ∃ t, x n = 4 * t + 3 := by
  unfold x
  split_ifs with h
  · exact ⟨(6 * n + 1) / 4, by omega⟩
  · exact ⟨(6 * n - 1) / 4, by omega⟩

lemma f_val (t : ℕ) : f (4 * t + 3) = 6 * t + 5 := by
  unfold f
  have h : 3 * (4 * t + 3) + 1 = 2 * (6 * t + 5) := by ring
  rw [h]
  have hv : padicValNat 2 (2 * (6 * t + 5)) = 1 := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
      padicValNat.eq_zero_of_not_dvd (by omega)]
  rw [hv, pow_one, Nat.mul_div_cancel_left _ (by norm_num)]

lemma a_ne_one (n : ℕ) (hn : 1 ≤ n) : a n ≠ 1 := by
  intro ha
  obtain ⟨t, ht⟩ := x_mod4 n hn
  have hne : {e : ℕ | 1 ≤ e ∧ f^[e] (x n) < x n}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    unfold a at ha
    rw [hc, Nat.sInf_empty] at ha
    omega
  have hm := Nat.sInf_mem hne
  unfold a at ha
  rw [ha] at hm
  obtain ⟨_, hm⟩ := hm
  simp only [Function.iterate_one] at hm
  rw [ht, f_val] at hm
  omega

end OMA.S_oeis_a340739

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a340739.main) := by
  intro h
  apply h 1 le_rfl
  convert Set.finite_empty
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hn, ha⟩
  exact OMA.S_oeis_a340739.a_ne_one n hn ha
