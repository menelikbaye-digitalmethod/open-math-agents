import OMAStatements.S_oeis_a098807

theorem OMA.solution : type_of% @OMA.S_oeis_a098807.main := by
  refine ⟨fun k ⟨_, p, a, b, c⟩ => Nat.even_iff.2 ?_, fun k ⟨r, e⟩ h => ⟨fun ⟨_, p, a, b, c⟩ => ?_, fun ⟨a, b⟩ => ⟨by omega, k+3, a, by norm_num, by convert b using 1; omega⟩⟩⟩
  · have := b.two_le; have := a.eq_two_or_odd; have := c.eq_two_or_odd; omega
  · have := b.two_le
    have := a.eq_one_or_self_of_dvd 3
    have := b.eq_one_or_self_of_dvd 3
    have := c.eq_one_or_self_of_dvd 3
    obtain rfl : p = k + 3 := by rcases (by omega : k % 3 = 1 ∨ k % 3 = 2) with h | h <;> omega
    exact ⟨a, by convert c using 1; omega⟩
