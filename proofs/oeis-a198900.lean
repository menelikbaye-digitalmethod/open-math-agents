import OMAStatements.S_oeis_a198900


open OMA.S_oeis_a198900 Finset

def gg (L : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n+1, t => ((t:ℤ)*t+t+1) * gg L n t + (if t+2 < L then 2*((t:ℤ)+1) * gg L n (t+1) else 0) +
      (if t+3 < L then gg L n (t+2) else 0)

theorem ext_eq (L : ℕ) : ∀ n t a b, a < t+2 → b < t+2 → a ≠ b → extensions L n t a b = gg L n t := by
  intro n
  induction n with
  | zero => intro t a b _ _ _; simp [extensions, gg]
  | succ n ih =>
    intro t a b ha hb hab
    simp only [extensions, gg]
    rw [sum_eq_card_nsmul (s := (range (t+2)).erase b) fun y hy =>
        ih t b y hb (by simp at hy; omega) (by simp at hy; omega),
      sum_eq_card_nsmul (s := ((range (t+2)).erase a).erase b) (b := t • gg L n t) fun x hx => by
        simp at hx
        rw [sum_eq_card_nsmul (s := ((range (t+2)).erase b).erase x) fun y hy =>
          ih t x y (by omega) (by simp at hy; omega) (by simp at hy; omega)]
        simp [card_erase_of_mem, hx, hb],
      sum_eq_card_nsmul (s := (range (t+2)).erase b) fun y hy =>
        ih (t+1) (t+2) y (by omega) (by simp at hy; omega) (by simp at hy; omega),
      sum_eq_card_nsmul (s := (range (t+2)).erase a) fun x hx =>
        ih (t+1) x (t+2) (by simp at hx; omega) (by omega) (by simp at hx; omega),
      ih (t+2) (t+2) (t+3) (by omega) (by omega) (by omega)]
    simp [card_erase_of_mem, ha, hb, Ne.symm hab]
    split_ifs <;> push_cast <;> ring

theorem gg_closed : ∀ n : ℕ,
6 * gg 5 n 0 = 2 * 1^n + 3 * 3^n + 1 * 13^n ∧
    2 * gg 5 n 1 = 1 * 3^n + 1 * 13^n ∧
    1 * gg 5 n 2 = 1 * 13^n ∧
    1 * gg 5 n 3 = 1 * 13^n := by
  intro n
  induction n with
  | zero => simp [gg]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    simp only [one_pow] at h0
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [gg, pow_succ, one_pow] <;> linarith


theorem seq_eq (m : ℕ) : 6 * OMA.S_oeis_a198900.sequence (m+1) = 2 + 3 * 3^m + 13^m := by
  have : OMA.S_oeis_a198900.sequence (m+1) = gg 5 m 0 := by
    show extensions 5 m 0 0 1 = _
    exact ext_eq 5 m 0 0 1 (by omega) (by omega) (by omega)
  rw [this]
  have := (gg_closed m).1
  simpa using this

theorem OMA.solution : type_of% @OMA.S_oeis_a198900.main := by
  have hs : ∀ m : ℕ, 78 * OMA.S_oeis_a198900.sequence (m+1) = 26 + 13*3^(m+1) + 13^(m+1) := by
    intro m
    have := seq_eq m
    rw [pow_succ, pow_succ]
    linarith
  refine ⟨hs, ?_⟩
  have s0 : OMA.S_oeis_a198900.sequence 0 = 0 := rfl
  have s1 : OMA.S_oeis_a198900.sequence 1 = 1 := by have := hs 0; norm_num at this; omega
  have s2 : OMA.S_oeis_a198900.sequence 2 = 4 := by have := hs 1; norm_num at this; omega
  have s3 : OMA.S_oeis_a198900.sequence 3 = 33 := by have := hs 2; norm_num at this; omega
  intro n
  rcases n with _ | _ | _ | _ | n
  · simp [delayed, numerator, s0]
  · simp [delayed, numerator, s0, s1]
  · simp [delayed, numerator, s0, s1, s2]
  · simp [delayed, numerator, s0, s1, s2, s3]
  · simp only [delayed, numerator, if_pos (by omega : 0 ≤ n + 4), if_pos (by omega : 1 ≤ n + 4),
      if_pos (by omega : 2 ≤ n + 4), if_pos (by omega : 3 ≤ n + 4), if_neg (by omega : n + 4 ≠ 1),
      if_neg (by omega : n + 4 ≠ 2), if_neg (by omega : n + 4 ≠ 3), show n + 4 - 0 = n + 3 + 1 by omega,
      show n + 4 - 1 = n + 2 + 1 by omega, show n + 4 - 2 = n + 1 + 1 by omega,
      show n + 4 - 3 = n + 1 by omega]
    have := hs (n+3); have := hs (n+2); have := hs (n+1); have := hs n
    simp only [pow_succ] at *
    linarith
