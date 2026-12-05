import OMAStatements.S_oeis_a400127
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a400127 Real Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a400127.main := by
  intro n _
  have l := log_pos one_lt_two
  have I : Irrational (log 3 / log 2) := by
    rintro ⟨q, h⟩
    obtain ⟨N, e⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (Rat.cast_nonneg.1 (h ▸ by positivity : (0:ℝ) ≤ q)))
    have u : 3 ^ q.den = 2 ^ N := Nat.cast_injective (R := ℝ) (log_injOn_pos (by simp) (by simp) (by
      rw [Rat.cast_def, e] at h
      field_simp at h
      simp at h ⊢
      linarith))
    exact absurd (Nat.prime_three.dvd_of_dvd_pow (u ▸ dvd_pow_self 3 q.den_nz)) (by norm_num)
  have : Fact (0 < log 2) := ⟨l⟩
  have T (A : ℕ) (h : 0 < A) : ∃ k j, A * 2 ^ j ≤ 3 ^ k ∧ 3 ^ k < (A + 1) * 2 ^ j := by
    obtain ⟨k, x, ⟨a, b⟩, e⟩ := (denseRange_zsmul_iff_nsmul.1 (AddCircle.denseRange_zsmul_coe_iff.2 I)).exists_mem_open
      (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)
      ((Set.nonempty_Ioo.2 (log_lt_log (by positivity) (lt_add_one (A:ℝ)))).image _)
    obtain ⟨j, c⟩ := QuotientAddGroup.eq.1 e
    obtain ⟨i, rfl | rfl⟩ := j.eq_nat_or_neg <;> simp at c <;>
      [refine ⟨k, i, le_of_lt ?_, ?_⟩; refine (by omega : A < 3 ^ k * 2 ^ i → 3 ^ k * 2 ^ i < A + 1 → _) ?_ ?_] <;>
      refine Nat.cast_lt.1 ((log_lt_log_iff (by positivity) (by positivity)).1 ?_) <;>
      simp [log_mul, h.ne', A.cast_add_one_ne_zero] <;> linarith
  choose g j c using fun w => T (2 ^ n + w % 2 ^ n) (by positivity)
  refine ⟨(range (2 ^ n)).sup g, fun w v => ⟨g w, le_sup (by simpa), j w,
    (Nat.pow_le_pow_right two_pos (Nat.sub_le _ 1)).trans (by rw [pow_add]; linarith [(c w).1, Nat.zero_le (w % 2 ^ n * 2 ^ j w)]), ?_⟩⟩
  rw [Nat.div_eq_of_lt_le (c w).1 (c w).2]
  simp [Nat.mod_eq_of_lt v]
