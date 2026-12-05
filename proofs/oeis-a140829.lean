import OMAStatements.S_oeis_a140829

open OMA.S_oeis_a140829

private lemma step {n d c : ℕ} (hn : a n = d) (hc : c ≠ 0) (hd : 0 < d)
    (h1 : (c - 1) * d < Nat.fib (n + 1)) (h2 : Nat.fib (n + 1) ≤ c * d) : a (n + 1) = c := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  show ⌈(Nat.fib (n + 1) : ℚ) / (a n : ℚ)⌉₊ = c
  rw [hn, Nat.ceil_eq_iff hc, lt_div_iff₀ hd', div_le_iff₀ hd']
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma cassini (k : ℕ) :
    (Nat.fib (k + 1) : ℤ) ^ 2 - Nat.fib k * Nat.fib (k + 1) - (Nat.fib k : ℤ) ^ 2 = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.fib_add_two, pow_succ]; push_cast; linear_combination -ih

private lemma closedZ (k : ℕ) (hk : 2 ≤ k) :
    (a (2 * k + 4) : ℤ) = 2 * Nat.fib k + Nat.fib (k + 1) + 1 ∧
    (a (2 * k + 5) : ℤ) = 2 * Nat.fib k + 3 * Nat.fib (k + 1) - 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h0 : a 0 = 1 := rfl
    have h1 : a 1 = 1 := step h0 (by omega) (by omega) (by decide) (by decide)
    have h2 : a 2 = 1 := step h1 (by omega) (by omega) (by decide) (by decide)
    have h3 : a 3 = 2 := step h2 (by omega) (by omega) (by decide) (by decide)
    have h4 : a 4 = 2 := step h3 (by omega) (by omega) (by decide) (by decide)
    have h5 : a 5 = 3 := step h4 (by omega) (by omega) (by decide) (by decide)
    have h6 : a 6 = 3 := step h5 (by omega) (by omega) (by decide) (by decide)
    have h7 : a 7 = 5 := step h6 (by omega) (by omega) (by decide) (by decide)
    have h8 : a 8 = 5 := step h7 (by omega) (by omega) (by decide) (by decide)
    have h9 : a 9 = 7 := step h8 (by omega) (by omega) (by decide) (by decide)
    have f2 : Nat.fib 2 = 1 := by decide
    have f3 : Nat.fib 3 = 2 := by decide
    rw [show 2 * 2 + 4 = 8 by rfl, show 2 * 2 + 5 = 9 by rfl, h8, h9, f2, f3]; norm_num
  | succ k hk ih =>
    obtain ⟨_, hO⟩ := ih
    have hk0 : 1 ≤ Nat.fib k := Nat.fib_pos.mpr (by omega)
    have hk1 : Nat.fib k + 1 ≤ Nat.fib (k + 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.fib_add_two]; have := Nat.fib_pos.mpr (show 0 < j by omega); omega
    have hC := cassini k
    have hCb : (-1 : ℤ) ≤ (-1) ^ k ∧ (-1 : ℤ) ^ k ≤ 1 := by
      rcases Nat.even_or_odd k with h | h <;> simp [h.neg_one_pow]
    have hCu : (1 : ℤ) ≤ (-1) ^ k + Nat.fib k := by
      rcases eq_or_lt_of_le hk with rfl | h3
      · have : Nat.fib 2 = 1 := by decide
        rw [this]; norm_num
      · have h2 : 2 ≤ Nat.fib k := (show 2 = Nat.fib 3 by decide) ▸ Nat.fib_mono h3
        omega
    have f2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have f3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have f4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
    have hfe : Nat.fib (2 * k + 6) =
        Nat.fib (k + 3) * Nat.fib (k + 2) + Nat.fib (k + 4) * Nat.fib (k + 3) := by
      rw [show 2 * k + 6 = (k + 3) + (k + 2) + 1 by ring, Nat.fib_add]
    have hfo : Nat.fib (2 * k + 7) =
        Nat.fib (k + 3) * Nat.fib (k + 3) + Nat.fib (k + 4) * Nat.fib (k + 4) := by
      rw [show 2 * k + 7 = (k + 3) + (k + 3) + 1 by ring, Nat.fib_add]
    have hE : a (2 * (k + 1) + 4) = 2 * Nat.fib (k + 1) + Nat.fib (k + 2) + 1 := by
      rw [show 2 * (k + 1) + 4 = (2 * k + 5) + 1 by ring]
      apply step rfl (by omega) (by omega)
      · rw [show 2 * k + 5 + 1 = 2 * k + 6 by ring, hfe, f4, f3, f2]
        simp only [Nat.add_sub_cancel]; zify; rw [hO]; nlinarith
      · rw [show 2 * k + 5 + 1 = 2 * k + 6 by ring, hfe, f4, f3, f2]
        zify; rw [hO]; nlinarith
    have hO2 : a (2 * (k + 1) + 5) = 2 * Nat.fib (k + 1) + 3 * Nat.fib (k + 2) - 1 := by
      rw [show 2 * (k + 1) + 5 = (2 * (k + 1) + 4) + 1 by ring]
      apply step hE (by omega) (by omega)
      · rw [show 2 * (k + 1) + 4 + 1 = 2 * k + 7 by ring, hfo, f4, f3, f2]
        zify [show 1 ≤ 2 * Nat.fib (k + 1) + 3 * (Nat.fib k + Nat.fib (k + 1)) by omega,
              show 1 ≤ 2 * Nat.fib (k + 1) + 3 * (Nat.fib k + Nat.fib (k + 1)) - 1 by omega]
        nlinarith
      · rw [show 2 * (k + 1) + 4 + 1 = 2 * k + 7 by ring, hfo, f4, f3, f2]
        zify [show 1 ≤ 2 * Nat.fib (k + 1) + 3 * (Nat.fib k + Nat.fib (k + 1)) by omega]
        nlinarith
    refine ⟨by rw [hE]; push_cast; ring, ?_⟩
    rw [hO2]; zify [show 1 ≤ 2 * Nat.fib (k + 1) + 3 * Nat.fib (k + 2) by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a140829.main := by
  intro n hn
  have F (t : ℕ) : (Nat.fib (t + 2) : ℤ) = Nat.fib t + Nat.fib (t + 1) := by
    rw [Nat.fib_add_two]; push_cast; ring
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · obtain ⟨t, rfl⟩ : ∃ t, j = t + 7 := ⟨j - 7, by omega⟩
    rw [show 2 * (t + 7) - 1 = 2 * (t + 4) + 5 by omega,
        show 2 * (t + 7) - 2 = 2 * (t + 4) + 4 by omega,
        show 2 * (t + 7) - 3 = 2 * (t + 3) + 5 by omega,
        show 2 * (t + 7) - 4 = 2 * (t + 3) + 4 by omega,
        show 2 * (t + 7) - 5 = 2 * (t + 2) + 5 by omega,
        show 2 * (t + 7) = 2 * (t + 5) + 4 by omega,
        (closedZ (t + 5) (by omega)).1, (closedZ (t + 4) (by omega)).1, (closedZ (t + 4) (by omega)).2,
        (closedZ (t + 3) (by omega)).1, (closedZ (t + 3) (by omega)).2, (closedZ (t + 2) (by omega)).2]
    linarith [F (t + 1), F (t + 2), F (t + 3), F (t + 4)]
  · obtain ⟨t, rfl⟩ : ∃ t, j = t + 6 := ⟨j - 6, by omega⟩
    rw [show 2 * (t + 6) + 1 - 1 = 2 * (t + 4) + 4 by omega,
        show 2 * (t + 6) + 1 - 2 = 2 * (t + 3) + 5 by omega,
        show 2 * (t + 6) + 1 - 3 = 2 * (t + 3) + 4 by omega,
        show 2 * (t + 6) + 1 - 4 = 2 * (t + 2) + 5 by omega,
        show 2 * (t + 6) + 1 - 5 = 2 * (t + 2) + 4 by omega,
        show 2 * (t + 6) + 1 = 2 * (t + 4) + 5 by omega,
        (closedZ (t + 4) (by omega)).1, (closedZ (t + 4) (by omega)).2, (closedZ (t + 3) (by omega)).1,
        (closedZ (t + 3) (by omega)).2, (closedZ (t + 2) (by omega)).1, (closedZ (t + 2) (by omega)).2]
    linarith [F (t + 1), F (t + 2), F (t + 3)]
