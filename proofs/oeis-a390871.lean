import OMAStatements.S_oeis_a390871

theorem OMA.solution : type_of% @OMA.S_oeis_a390871.main := by
  intro k a p m r _ b h
  have := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have u := Nat.lt_pow_succ_log_self one_lt_two k
  generalize Nat.log 2 k = f at *
  obtain ⟨d, rfl⟩ : ∃ d, k = r + d := ⟨k - r, by omega⟩
  have : (r + d) ^ 2 = r ^ 2 + d * (2 * r + d) := by ring
  have h : d * (2 * r + d) + 1 = 2 ^ m := by have := Nat.two_pow_pos m; omega
  constructor <;> by_contra c
  · obtain _ | m := m
    · simp at h; omega
    have := Nat.pow_le_pow_right two_pos (by omega : m ≤ f + 1)
    rw [pow_succ] at h this
    obtain _ | _ | _ | d := d <;> try omega
    · exact p ⟨m, by omega⟩
    · nlinarith
  · nlinarith [Nat.mul_le_mul u u, pow_add 2 f.succ f.succ, Nat.pow_le_pow_right two_pos (by omega : f.succ + f.succ ≤ m)]
