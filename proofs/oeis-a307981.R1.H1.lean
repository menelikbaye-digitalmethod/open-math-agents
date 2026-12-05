import OMAReductions.R_oeis_a307981_R1

theorem bounded : ∀ n : ℕ, n ≤ 200 →
    ∃ x : Fin 6, ∃ y : Fin 5, ∃ z : Fin 5, ∃ w : Fin 10,
      (x : ℕ)^3 + 2*(y:ℕ)^3 + 3*(z:ℕ)^3 + (w:ℕ)*((w:ℕ)+1)*((w:ℕ)+2)/6 = n := by
  intro n hn
  interval_cases n
  all_goals decide

theorem OMA.solution : OMA.R_oeis_a307981_R1.H1 := by
  intro n hn
  obtain ⟨x, y, z, w, heq⟩ := bounded n hn
  exact ⟨(x : ℕ), (y : ℕ), (z : ℕ), (w : ℕ), heq⟩
