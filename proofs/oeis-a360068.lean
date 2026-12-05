import OMAStatements.S_oeis_a360068

open OMA.S_oeis_a360068 Multiset in
theorem OMA.solution : type_of% @OMA.S_oeis_a360068.main := by
  intro n hn hsq
  rw [a, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  rw [meanParts, meanMult, toFinset_sum_count_eq, p.parts_sum] at hp
  have h1 y (hy : y ∈ p.parts) : 1 ≤ y := p.parts_pos hy
  have s := p.parts_sum
  have hL : 0 < card p.parts := card_pos.2 fun h => by simp [h] at s; omega
  have hk := Finset.card_pos.2 (toFinset_nonempty.2 (card_pos.1 hL))
  rw [div_eq_div_iff (by exact_mod_cast hL.ne') (by exact_mod_cast hk.ne')] at hp
  have e : n * p.parts.toFinset.card = card p.parts * card p.parts := by exact_mod_cast hp
  have d := Nat.le_of_dvd hL ((hsq.dvd_pow_iff_dvd two_ne_zero).1 ⟨_, by rw [sq, e]⟩)
  have c := card_nsmul_le_sum h1
  rw [smul_eq_mul, mul_one, s] at c
  obtain ⟨x, hx, hx1⟩ := Finset.exists_mem_ne (show 1 < p.parts.toFinset.card by nlinarith) 1
  rw [mem_toFinset] at hx
  have f := card_nsmul_le_sum fun y hy => h1 y (mem_of_mem_erase (b := x) hy)
  rw [smul_eq_mul, mul_one] at f
  have := sum_erase hx
  have := card_erase_add_one hx
  have := h1 x hx
  omega
