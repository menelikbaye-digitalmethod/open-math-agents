import OMAStatements.S_oeis_a304030

open OMA.S_oeis_a304030

theorem not_n {n t : ℕ} (hn : 1 < n) (hr : ∃ t, x n t = 1) (ht : 1 ≤ t) (h : t ≤ stop n) :
    x n t ≠ n := by
  intro hx
  have h1 : x n (stop n) = 1 := Nat.sInf_mem hr
  have e := Function.iterate_add_apply collatz (stop n - t) t n
  rw [Nat.sub_add_cancel h] at e
  rw [x] at hx; rw [hx] at e
  have : stop n ≤ stop n - t := Nat.sInf_le (e.symm.trans h1 :)
  have : stop n ≠ 0 := by rintro h; simp [h, x] at h1; omega
  omega

theorem parity {n : ℕ} (hn : 1 < n) (hr : ∃ t, x n t = 1) (T : ℕ) (hT : 1 ≤ T) : T ≤ stop n →
    ((Finset.range T).filter fun t => ((x n (t + 1) : ℤ) - n) * ((x n t : ℤ) - n) < 0).card % 2 =
      if (x n T < n ↔ x n 1 < n) then 0 else 1 := by
  induction T, hT using Nat.le_induction with
  | base => intro; rw [Finset.range_one, Finset.filter_singleton, if_neg (by simp [x])]; simp
  | succ T hT ih =>
    intro h
    have := not_n hn hr hT (by omega)
    have := not_n hn hr (by omega : 1 ≤ T + 1) h
    have ih := ih (by omega)
    rw [Finset.range_add_one, Finset.filter_insert, apply_ite Finset.card,
      Finset.card_insert_of_notMem (by simp)]
    simp only [mul_neg_iff] at *
    split_ifs at ih ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a304030.main := by
  intro hC n hn
  have hr := hC n (by omega)
  have h1 : x n (stop n) = 1 := Nat.sInf_mem hr
  unfold crossings
  rw [parity hn hr _ (Nat.pos_of_ne_zero (by rintro h; simp [h, x] at h1; omega)) le_rfl, h1]
  simp only [x, Function.iterate_one, collatz]
  split_ifs <;> omega
