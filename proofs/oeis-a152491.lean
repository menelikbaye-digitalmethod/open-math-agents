import OMAStatements.S_oeis_a152491

abbrev s n := (Nat.digits 10 n).sum
lemma C n : 0 < n → 0 < s n ∧ 2*s n^2 ≤ n+549 ∧ (n + s n ∣ n * s n → n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 18 ∨ n = 72) :=
  if h' : n < 1000 then by revert n; decide +kernel else fun h => by
    have ⟨_, _, _⟩ := C (n/10) (by omega)
    have ⟨k, l⟩ : s n ≤ s (n/10) + 9 ∧ 0 < s n := by rw [s, Nat.digits_def' (by simp) h, List.sum_cons, ← s]; omega
    have q : 2*s n^2 ≤ n+549 := by nlinarith [sq_nonneg (s (n/10) - 18 : ℤ), mul_le_mul' k k, n.div_mul_le_self 10]
    exact ⟨l, q, fun ⟨c, _⟩ => by by_cases c < s n <;> nlinarith⟩
theorem OMA.solution : type_of% @OMA.S_oeis_a152491.main := by
  ext n
  constructor
  rintro ⟨hn, c, _, h⟩
  have ⟨_, _, d⟩ := C n hn
  field_simp at h
  norm_cast at h
  exact d ⟨c, by linarith⟩
  intro h
  use ?_, n*9/(n+9) <;> obtain rfl|rfl|rfl|rfl|rfl|rfl := h <;> norm_num
