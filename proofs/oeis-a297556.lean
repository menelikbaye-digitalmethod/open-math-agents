import OMAStatements.S_oeis_a297556

-- Original Lean proof: @bnb9001.
-- Two appended digits increase the variation by at most 3. Appending 03 attains 3,
-- and any suffix that attains 3 has numerical value at least 3.

open OMA.S_oeis_a297556

private def b : ℕ → ℕ
  | 0 => 1
  | 1 => 6
  | 2 => 7
  | n + 3 => 16 * b n + 3

private lemma uv_two_digits (x : ℕ) (h : 16 ≤ x) :
    uv x = (x % 4 - x / 4 % 4) + (x / 4 % 4 - x / 16 % 4) + uv (x / 16) := by
  unfold uv
  rw [Nat.digits_def' (by decide) (by omega : 0 < x),
    Nat.digits_def' (by decide) (by omega : 0 < x / 4),
    show x / 4 / 4 = x / 16 by omega,
    Nat.digits_def' (by decide) (by omega : 0 < x / 16)]
  simp only [uvList]
  omega

private lemma table : (∀ x : Fin 16, uv x < 3) ∧ ∀ n : Fin 3,
    0 < b n ∧ uv (b n) = n ∧ b n < 16 ∧
    ∀ x : Fin 16, 0 < x → (n : ℕ) ≤ uv x → b n ≤ x := by decide

private lemma certificate (n : ℕ) :
    0 < b n ∧ uv (b n) = n ∧ ∀ x, 0 < x → n ≤ uv x → b n ≤ x := by
  induction n using Nat.strongRecOn
  rename_i n ih
  by_cases h : n < 3
  · obtain ⟨hp, hv, hb, hmin⟩ := table.2 ⟨n, h⟩
    change b n < 16 at hb
    refine ⟨hp, hv, fun x hx hux => ?_⟩
    by_cases hl : x < 16
    · exact hmin ⟨x, hl⟩ hx hux
    · omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨hp, hv, hmin⟩ := ih m (by omega)
    simp only [b]
    refine ⟨by omega, ?_, ?_⟩
    · rw [uv_two_digits _ (by omega), show (16 * b m + 3) / 16 = b m by omega, hv]
      omega
    · intro x hx hux
      by_cases hl : x < 16
      · have : uv x < 3 := table.1 ⟨x, hl⟩
        omega
      · have e := uv_two_digits x (by omega)
        have := hmin (x / 16) (by omega) (by omega)
        by_cases he : x / 16 = b m
        · rw [he, hv] at e
          omega
        · omega

private lemma a_eq_b (n : ℕ) : a n = (b n : ℤ) := by
  match n with
  | 0 | 1 | 2 | 3 => rfl
  | n + 4 =>
    rw [a, a_eq_b (n + 3), a_eq_b (n + 1), a_eq_b n, b, b]
    push_cast
    ring
termination_by structural n

theorem OMA.solution : type_of% @OMA.S_oeis_a297556.main := by
  intro n
  rw [a_eq_b, Int.toNat_natCast]
  obtain ⟨hp, hv, hmin⟩ := certificate n
  exact ⟨⟨hp, hv⟩, fun x ⟨hx, hux⟩ => hmin x hx hux.ge⟩
