import OMAReductions.R_oeis_a397826_R1

-- Credit: @DTitovAI

open OMA.S_oeis_a397826

private theorem tab_length (i : ℕ) : (tab i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [tab, ih]

private theorem tab_getD_eq_b (j i : ℕ) (hj : j < i) : (tab i).getD j 0 = b j := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hji : j < i
    · rw [tab, List.getD_append _ _ _ _ ((tab_length i).symm ▸ hji)]
      exact ih hji
    · have h : j = i := by omega
      subst j
      rfl

private theorem b_zero : b 0 = 2 := rfl

/-- Coprimality restrictions on a label are inherited by any integer whose
prime divisors all divide that label. An unused smaller integer of this form
would therefore contradict the greedy choice. -/
theorem OMA.solution : OMA.R_oeis_a397826_R1.H2 := by
  intro i m hm hle hsupport
  by_cases heq : m = b i
  · exact ⟨i, le_rfl, heq.symm⟩
  by_cases htwo : m = 2
  · exact ⟨0, Nat.zero_le _, b_zero.trans htwo.symm⟩
  have hi : i ≠ 0 := by
    rintro rfl
    rw [b_zero] at hle
    omega
  let A : Set ℕ := {n | 2 < n ∧ n ∉ tab i ∧
    ∀ j < i, Adj (pos j) (pos i) → Nat.Coprime n ((tab i).getD j 0)}
  have hb : b i = sInf A := by
    unfold b
    rw [tab, if_neg hi, List.getD_append_right _ _ _ _ (by rw [tab_length])]
    simp [tab_length, A]
  have hA : A.Nonempty := by
    by_contra h
    have hA0 : A = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [hA0, Nat.sInf_empty] at hb
    omega
  have hchosen : b i ∈ A := hb ▸ (Nat.sInf_mem hA)
  by_cases hw : m ∈ tab i
  · obtain ⟨j, hj, hjm⟩ := List.mem_iff_getElem.mp hw
    have hji : j < i := hj.trans_eq (tab_length i)
    refine ⟨j, hji.le, ?_⟩
    rw [← tab_getD_eq_b j i hji, List.getD_eq_getElem _ _ hj]
    exact hjm
  have hmw : m ∈ A := by
    refine ⟨by omega, hw, ?_⟩
    intro j hj hadj
    by_contra hn
    obtain ⟨p, hp, hpm, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hcoprime := hchosen.2.2 j hj hadj
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hsupport p hp hpm, hpj⟩) hcoprime
  have hmin := Nat.sInf_le hmw
  rw [← hb] at hmin
  omega
