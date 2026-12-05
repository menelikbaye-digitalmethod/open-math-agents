import OMAStatements.S_oeis_a226661

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a226661 Function

theorem OMA.solution : type_of% @OMA.S_oeis_a226661.main := by
  rintro (_|n) h
  · omega
  obtain ⟨a, ha⟩ : ∃ a, a + 2*2^n = 3*3^n := ⟨_, Nat.sub_add_cancel (by gcongr <;> omega)⟩
  have : 3^n % 2 = 1 := by simp [Nat.pow_mod]
  have hm := Nat.one_lt_two_pow (Nat.totient_pos.2 (by omega : 0 < a)).ne'
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hm.le).1
    (Nat.ModEq.pow_totient (Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega)))).symm
  generalize a.totient = m at *
  have : 0 < c := by cases c <;> omega
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = 2*(2^n*c) := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  have e : a*c + 2*(2^n*c) = 3*(3^n*c) := by linear_combination c * ha
  have o : ∀ i j, i + j = n → (T k)^[i] 1 + k = 2*(3^i*2^j*c) ∧ i < (T k)^[i] 1 := by
    intro i
    induction i with
    | zero => intro j h; simp [show j = n by omega]; omega
    | succ i ih =>
      intro j h
      have := ih (j+1) (by omega)
      simp only [iterate_succ_apply', T, Nat.even_iff]
      split_ifs <;> ring_nf at this ⊢ <;> omega
  have v : ∀ j l, (T k)^[j] (2^j*l) = l := by
    intro j; induction j <;> simp [iterate_succ_apply', pow_succ, mul_assoc, T, *]
  have y : (T k)^[n+1] 1 = 2^m := by
    have := (o n 0 rfl).1
    simp at this
    simp only [iterate_succ_apply', T, Nat.even_iff]
    split_ifs <;> omega
  have s : ∀ i < m + (n+1), (i ≤ n ∧ (T k)^[i] 1 % 2 = 1 ∧ i < (T k)^[i] 1) ∨
      (T k)^[i] 1 % 2 = 0 ∧ n < i := by
    intro i hi
    by_cases h : i ≤ n
    · have := o i (n - i) (by omega); omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + (n+1) := ⟨i - (n+1), by omega⟩
      obtain ⟨l, hl⟩ : ∃ l, m = j + l + 1 := ⟨m - j - 1, by omega⟩
      rw [iterate_add_apply, y, hl, show 2^(j+l+1) = 2^j*(2*2^l) by ring, v]
      omega
  have hP : IsPeriodicPt (T k) (m+(n+1)) 1 := by
    rw [IsPeriodicPt, IsFixedPt, iterate_add_apply, y]; simpa using v m 1
  have hp : minimalPeriod (T k) 1 = m + (n+1) := by
    have := hP.minimalPeriod_le (by omega)
    have := hP.minimalPeriod_pos (by omega)
    have := s (minimalPeriod (T k) 1)
    rw [iterate_minimalPeriod] at this
    omega
  refine ⟨k, by omega, Nat.odd_iff.2 (by omega), 1, one_pos, mk_mem_periodicPts (by omega) hP,
    fun d h => Nat.dvd_one.1 (h 0), ?_⟩
  rw [oddCount, hp]
  convert Finset.card_range (n+1)
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Nat.odd_iff]
  have := s i
  omega
