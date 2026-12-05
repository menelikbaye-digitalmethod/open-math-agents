import OMAStatements.S_oeis_a297444

/-! The least positive integer of a prescribed ternary down-variation. -/
-- Credit: @STARDUSTLC666

open OMA.S_oeis_a297444

private lemma recurrence (n : ℕ) : a (n + 3) = 9 * a (n + 1) + 6 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change a (n + 3) + 9 * a (n + 2) - 9 * a (n + 1) = 9 * a (n + 2) + 6
    omega

-- Appending ternary digits t and u can add at most two units of variation.
private lemma append_pair {q t u : ℕ} (hq : 0 < q) (ht : t < 3) (hu : u < 3) :
    downVar (u + 3 * (t + 3 * q)) = (t - u) + (q % 3 - t) + downVar q := by
  unfold downVar
  rw [Nat.digits_add 3 (by decide) u (t + 3 * q) hu (Or.inr (by omega)),
    Nat.digits_add 3 (by decide) t q ht (Or.inr hq.ne'),
    Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hq.ne']
  simp only [down]
  omega

-- Every positive threshold is attained first at a multiple of three.
private lemma threshold (n : ℕ) : ∃ w : ℕ, (w : ℤ) = a (n + 1) ∧
    0 < w ∧ downVar w = n + 1 ∧ w % 3 = 0 ∧ ∀ m, n + 1 ≤ downVar m → w ≤ m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      refine ⟨3, rfl, by decide, by decide, by decide, ?_⟩
      intro m high
      by_contra! small
      exact (not_lt_of_ge high) ((by decide : ∀ i : Fin 3, downVar i < 1) ⟨m, small⟩)
    | 1 =>
      refine ⟨6, rfl, by decide, by decide, by decide, ?_⟩
      intro m high
      by_contra! small
      exact (not_lt_of_ge high) ((by decide : ∀ i : Fin 6, downVar i < 2) ⟨m, small⟩)
    | k + 2 =>
      obtain ⟨w, hw, pos, value, last, minimal⟩ := ih k (by omega)
      refine ⟨9 * w + 6, ?_, by omega, ?_, by omega, ?_⟩
      · rw [recurrence, ← hw]
        push_cast
        rfl
      · rw [show 9 * w + 6 = 0 + 3 * (2 + 3 * w) by omega,
          append_pair pos (by decide) (by decide), last, value]
        omega
      · intro m high
        have large : 9 ≤ m := by
          by_contra! small
          have h := (by decide : ∀ i : Fin 9, downVar i < 3) ⟨m, small⟩
          change downVar m < 3 at h
          omega
        have gain := append_pair (q := m / 9) (t := m / 3 % 3) (u := m % 3)
          (by omega) (by omega) (by omega)
        rw [show m % 3 + 3 * (m / 3 % 3 + 3 * (m / 9)) = m by omega] at gain
        have lower := minimal (m / 9) (by omega)
        by_cases same : m / 9 = w
        · rw [same, last, value] at gain
          omega
        · omega

theorem OMA.solution : type_of% @OMA.S_oeis_a297444.main := by
  rintro (_ | n)
  · exact ⟨1, rfl, ⟨by decide, by decide⟩, fun m hm => hm.1⟩
  · obtain ⟨w, hw, pos, value, _, minimal⟩ := threshold n
    exact ⟨w, hw, ⟨pos, value⟩, fun m hm => minimal m hm.2.ge⟩
