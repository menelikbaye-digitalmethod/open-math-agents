import OMAReductions.R_oeis_a007377_R1_H1_R1

-- Step oeis-a007377.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a007377.R1.H1.R1
-- Credit: @josusanmartin
-- For k at least 3 the last three digits of 2^k depend only on k mod 100, and for each listed residue they contain a 0, which is a genuine digit since 2^k exceeds 1000.

lemma oma_digit_mod (c p d r : ℕ) (hr : r < d) : (c % p ^ d) / p ^ r % p = c / p ^ r % p := by
  obtain ⟨m, rfl⟩ : ∃ m, d = r + (m + 1) := ⟨d - r - 1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero m))]

lemma oma_dig_mem : ∀ j D : ℕ, 10 ^ j ≤ D → D / 10 ^ j % 10 ∈ Nat.digits 10 D := by
  intro j
  induction j with
  | zero =>
    intro D h
    rw [Nat.digits_def' (by norm_num) (lt_of_lt_of_le (by norm_num) h)]
    simp
  | succ j ih =>
    intro D h
    rw [Nat.digits_def' (by norm_num) (lt_of_lt_of_le (by positivity) h),
      show D / 10 ^ (j + 1) = D / 10 / 10 ^ j by
        rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]]
    exact List.mem_cons_of_mem _
      (ih _ (by rw [Nat.le_div_iff_mul_le (by norm_num), ← pow_succ]; exact h))

lemma oma_fin (D m j t : ℕ) (h : 10 ^ j ≤ D) (hj : j < m) (hv : (D % 10 ^ m) / 10 ^ j % 10 = t) :
    t ∈ Nat.digits 10 D := by
  rw [oma_digit_mod D 10 m j hj] at hv
  rw [← hv]
  exact oma_dig_mem j D h

lemma oma_per : ∀ q s : ℕ, 3 ≤ s → 2 ^ (100 * q + s) % 10 ^ 3 = 2 ^ s % 10 ^ 3 := by
  intro q
  induction q with
  | zero => intro s _; simp
  | succ q ih =>
    intro s hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 3 := ⟨s - 3, by omega⟩
    rw [show 100 * (q + 1) + (t + 3) = 100 * q + (t + 103) by ring, ih (t + 103) (by omega),
      pow_add, pow_add, Nat.mul_mod, Nat.mul_mod (2 ^ t)]
    norm_num

theorem OMA.solution : OMA.R_oeis_a007377_R1_H1_R1.H1 := by
  intro k hk1 hk2 hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have key := oma_per (k / 100 - 1) (k % 100 + 100) (by omega)
  rw [show 100 * (k / 100 - 1) + (k % 100 + 100) = k by omega] at key
  have hb : 10 ^ 2 ≤ 2 ^ k :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 7 ≤ k by omega))
  obtain h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h := hr <;>
    rw [h] at key <;>
    first
      | exact oma_fin _ 3 1 0 (le_trans (by norm_num) hb) (by norm_num) (by rw [key]; decide)
      | exact oma_fin _ 3 2 0 (le_trans (by norm_num) hb) (by norm_num) (by rw [key]; decide)
