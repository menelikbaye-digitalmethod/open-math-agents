import OMAStatements.S_oeis_a309616

open OMA.S_oeis_a309616 Finset

theorem OMA.A309616w (m : ℕ) : representations m = ∑ t ∈ Icc (m / 2 - 4) (m / 2), representations t := by
  cases m with
  | zero => simp [representations]
  | succ m =>
    rw [representations]
    exact sum_congr rfl fun t ht => dif_pos (by have := (mem_Icc.1 ht).2; omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a309616.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  have s := sum_Ioc_add_eq_sum_Icc (f := representations) (show k ≤ k + 1 + 4 by omega)
  have t : ∑ t ∈ Icc k (k + 1 + 4), representations t = _ + representations (k + 5) :=
    sum_Icc_succ_top (by omega) _
  rw [← Icc_add_one_left_eq_Ioc] at s
  have e (j) : a (j + 5) = ∑ t ∈ Icc j (j + 4), representations t := by
    rw [a, OMA.A309616w]; simp
  have c (m) : a ((m + 2) / 2) = representations m := by
    rw [a, OMA.A309616w, OMA.A309616w m, show 2 * ((m + 2) / 2 - 1) / 2 = m / 2 by omega]
  show (a (k + 1 + 5) : ℤ) = a (k + 5) + a ((k + 5 + 2) / 2) - a ((k + 2) / 2)
  rw [e, e, c, c]
  omega
