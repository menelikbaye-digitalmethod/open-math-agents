import OMAStatements.S_oeis_a267442

namespace OMA.S_oeis_a267442

private def different (a b : Bool) : Bool := a != b
private def rule126 (a b c : Bool) : Bool := !(rule129 a b c)
private def rule90 (a _ c : Bool) : Bool := different a c
private def twice (rule : Bool → Bool → Bool → Bool) (a b c d e : Bool) : Bool :=
  rule (rule a b c) (rule b c d) (rule c d e)

private theorem two_steps (rule : Bool → Bool → Bool → Bool) (n : ℕ) (x : ℤ) :
    cell rule (n + 2) x = twice rule (cell rule n (x - 2)) (cell rule n (x - 1))
      (cell rule n x) (cell rule n (x + 1)) (cell rule n (x + 2)) := by
  simp only [cell, twice]
  rw [show x - 1 - 1 = x - 2 by omega, show x - 1 + 1 = x by omega,
    show x + 1 - 1 = x by omega, show x + 1 + 1 = x + 2 by omega]

private theorem complement (n : ℕ) (x : ℤ) :
    cell rule129 (n + 1) x = !(cell rule126 (n + 1) x) := by
  induction n generalizing x with
  | zero => simp [cell, rule126]
  | succ n ih =>
    change rule129 (cell rule129 (n + 1) (x - 1)) (cell rule129 (n + 1) x)
      (cell rule129 (n + 1) (x + 1)) = !(rule126 (cell rule126 (n + 1) (x - 1))
      (cell rule126 (n + 1) x) (cell rule126 (n + 1) (x + 1)))
    rw [ih, ih, ih]
    generalize cell rule126 (n + 1) (x - 1) = a
    generalize cell rule126 (n + 1) x = b
    generalize cell rule126 (n + 1) (x + 1) = c
    cases a <;> cases b <;> cases c <;> decide

private theorem symmetric (rule : Bool → Bool → Bool → Bool)
    (hr : ∀ a b c, rule a b c = rule c b a) (n : ℕ) (x : ℤ) :
    cell rule n (-x) = cell rule n x := by
  induction n generalizing x with
  | zero => simp [cell]
  | succ n ih =>
    simp only [cell.eq_2]
    rw [show -x - 1 = -(x + 1) by omega, show -x + 1 = -(x - 1) by omega, ih, ih, ih, hr]

private theorem sym126 (n : ℕ) (x : ℤ) : cell rule126 n (-x) = cell rule126 n x :=
  symmetric rule126 (by decide) n x

private theorem sym90 (n : ℕ) (x : ℤ) : cell rule90 n (-x) = cell rule90 n x :=
  symmetric rule90 (by decide) n x

private theorem mid90 (n : ℕ) : cell rule90 (n + 1) 0 = false := by
  simp only [cell.eq_2, rule90, Int.zero_sub, Int.zero_add, sym90]
  cases cell rule90 n 1 <;> decide

private theorem two90 (n : ℕ) (x : ℤ) :
    cell rule90 (n + 2) x = different (cell rule90 n (x - 2)) (cell rule90 n (x + 2)) := by
  rw [two_steps]
  change different (different (cell rule90 n (x - 2)) (cell rule90 n x))
    (different (cell rule90 n x) (cell rule90 n (x + 2))) = _
  generalize cell rule90 n (x - 2) = a
  generalize cell rule90 n x = b
  generalize cell rule90 n (x + 2) = c
  cases a <;> cases b <;> cases c <;> decide

private theorem even90 (n : ℕ) :
    ∀ x : ℤ, cell rule90 (2 * n) (2 * x) = cell rule90 n x := by
  induction n with
  | zero =>
    intro x
    have hz : (2 * x = 0) ↔ x = 0 := by omega
    simp [cell, hz]
  | succ n ih =>
    intro x
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, two90,
      show 2 * x - 2 = 2 * (x - 1) by omega, show 2 * x + 2 = 2 * (x + 1) by omega,
      ih, ih, cell.eq_2, rule90]

private theorem odd_place_even90 (n : ℕ) :
    ∀ x : ℤ, cell rule90 (2 * n) (2 * x + 1) = false := by
  induction n with
  | zero =>
    intro x
    have hx : 2 * x + 1 ≠ 0 := by omega
    simp [cell, hx]
  | succ n ih =>
    intro x
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, two90,
      show 2 * x + 1 - 2 = 2 * (x - 1) + 1 by omega,
      show 2 * x + 1 + 2 = 2 * (x + 1) + 1 by omega, ih, ih]
    decide

private theorem near90_odd (n : ℕ) :
    cell rule90 (2 * n + 1) 1 = different (cell rule90 n 0) (cell rule90 n 1) := by
  rw [cell.eq_2, rule90, show (1 : ℤ) - 1 = 2 * 0 by decide,
    show (1 : ℤ) + 1 = 2 * 1 by decide, even90, even90]

private theorem block126_mid (b : Bool) : twice rule126 b b false b b = false := by
  cases b <;> decide

private theorem block126_near (a b : Bool) :
    twice rule126 a false a a b = b ∧ twice rule126 false a a b b = b := by
  cases a <;> cases b <;> decide

private theorem block126_far (a b c : Bool) :
    twice rule126 a a b b c = different a c ∧ twice rule126 a b b c c = different a c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem step90 (n : ℕ) (x : ℤ) :
    cell rule90 (n + 1) x = different (cell rule90 n (x - 1)) (cell rule90 n (x + 1)) := rfl

private theorem paired126 (m : ℕ) :
    cell rule126 (2 * (m + 1)) 0 = false ∧
      ∀ j : ℕ, cell rule126 (2 * (m + 1)) (2 * (j : ℤ) + 1) = cell rule90 (m + 1) ((j : ℤ) + 1) ∧
        cell rule126 (2 * (m + 1)) (2 * (j : ℤ) + 2) = cell rule90 (m + 1) ((j : ℤ) + 1) := by
  induction m with
  | zero =>
    refine ⟨by decide, ?_⟩
    intro j
    cases j with
    | zero => decide
    | succ j =>
      have left_far (x : ℤ) (hx : 2 < x) : cell rule126 2 x = false := by
        rw [show (2 : ℕ) = 0 + 2 by rfl, two_steps]
        have e1 : x - 2 ≠ 0 := by omega
        have e2 : x - 1 ≠ 0 := by omega
        have e3 : x ≠ 0 := by omega
        have e4 : x + 1 ≠ 0 := by omega
        have e5 : x + 2 ≠ 0 := by omega
        have off (y : ℤ) (hy : y ≠ 0) : cell rule126 0 y = false := by simp [cell, hy]
        rw [off _ e1, off _ e2, off _ e3, off _ e4, off _ e5] <;> decide
      have right_far (x : ℤ) (hx : 1 < x) : cell rule90 1 x = false := by
        have e1 : x - 1 ≠ 0 := by omega
        have e2 : x + 1 ≠ 0 := by omega
        simp [cell, rule90, different, e1, e2]
      constructor <;> rw [left_far _ (by omega), right_far _ (by omega)]
  | succ m ih =>
    let t := 2 * (m + 1)
    have ht : 2 * (m + 1 + 1) = t + 2 := by dsimp [t]; omega
    rcases ih with ⟨hz, hp⟩
    have h1 : cell rule126 t 1 = cell rule90 (m + 1) 1 := (hp 0).1
    have h2 : cell rule126 t 2 = cell rule90 (m + 1) 1 := (hp 0).2
    have h3 : cell rule126 t 3 = cell rule90 (m + 1) 2 := (hp 1).1
    have h4 : cell rule126 t 4 = cell rule90 (m + 1) 2 := (hp 1).2
    rw [ht]
    refine ⟨?_, ?_⟩
    · rw [two_steps, Int.zero_sub, Int.zero_sub, Int.zero_add, Int.zero_add,
        sym126, sym126, hz, h1, h2, block126_mid]
    · intro j
      cases j with
      | zero =>
        change cell rule126 (t + 2) 1 = cell rule90 (m + 1 + 1) 1 ∧
          cell rule126 (t + 2) 2 = cell rule90 (m + 1 + 1) 1
        rw [two_steps _ _ 1, two_steps _ _ 2, step90 (m + 1) 1]
        norm_num only
        rw [sym126, hz, h1, h2, h3, h4, mid90]
        simpa [different] using block126_near (cell rule90 (m + 1) 1) (cell rule90 (m + 1) 2)
      | succ j =>
        let x : ℤ := j
        have a1 : cell rule126 t (2 * x + 1) = cell rule90 (m + 1) (x + 1) := (hp j).1
        have a2 : cell rule126 t (2 * x + 2) = cell rule90 (m + 1) (x + 1) := (hp j).2
        have b1 : cell rule126 t (2 * (x + 1) + 1) = cell rule90 (m + 1) (x + 2) := by
          simpa [x, Nat.cast_succ, add_assoc] using (hp (j + 1)).1
        have b2 : cell rule126 t (2 * (x + 1) + 2) = cell rule90 (m + 1) (x + 2) := by
          simpa [x, Nat.cast_succ, add_assoc] using (hp (j + 1)).2
        have c1 : cell rule126 t (2 * (x + 2) + 1) = cell rule90 (m + 1) (x + 3) := by
          simpa [x, Nat.cast_add, add_assoc] using (hp (j + 2)).1
        have c2 : cell rule126 t (2 * (x + 2) + 2) = cell rule90 (m + 1) (x + 3) := by
          simpa [x, Nat.cast_add, add_assoc] using (hp (j + 2)).2
        push_cast
        change cell rule126 (t + 2) (2 * (x + 1) + 1) = cell rule90 (m + 1 + 1) (x + 2) ∧
          cell rule126 (t + 2) (2 * (x + 1) + 2) = cell rule90 (m + 1 + 1) (x + 2)
        rw [two_steps _ _ (2 * (x + 1) + 1), two_steps _ _ (2 * (x + 1) + 2),
          show 2 * (x + 1) + 1 - 2 = 2 * x + 1 by omega,
          show 2 * (x + 1) + 1 - 1 = 2 * x + 2 by omega,
          show 2 * (x + 1) + 1 + 1 = 2 * (x + 1) + 2 by omega,
          show 2 * (x + 1) + 1 + 2 = 2 * (x + 2) + 1 by omega,
          show 2 * (x + 1) + 2 - 2 = 2 * x + 2 by omega,
          show 2 * (x + 1) + 2 - 1 = 2 * (x + 1) + 1 by omega,
          show 2 * (x + 1) + 2 + 1 = 2 * (x + 2) + 1 by omega,
          show 2 * (x + 1) + 2 + 2 = 2 * (x + 2) + 2 by omega,
          a1, a2, b1, b2, c1, c2, step90 (m + 1) (x + 2),
          show x + 2 - 1 = x + 1 by omega, show x + 2 + 1 = x + 3 by omega]
        exact block126_far _ _ _

private theorem odd_mid126 (m : ℕ) : cell rule126 (2 * (m + 1) + 1) 0 = cell rule90 (m + 1) 1 := by
  obtain ⟨hz, hp⟩ := paired126 m
  have h1 : cell rule126 (2 * (m + 1)) 1 = cell rule90 (m + 1) 1 := (hp 0).1
  change rule126 (cell rule126 (2 * (m + 1)) (0 - 1)) (cell rule126 (2 * (m + 1)) 0)
    (cell rule126 (2 * (m + 1)) (0 + 1)) = cell rule90 (m + 1) 1
  simp only [Int.zero_sub, Int.zero_add, sym126, hz, h1]
  cases cell rule90 (m + 1) 1 <;> decide

private theorem twice_is_pow_two (m : ℕ) :
    (∃ k : ℕ, 2 * (m + 1) = 2 ^ k) ↔ ∃ k : ℕ, m + 1 = 2 ^ k := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk
    | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [pow_succ, hk, Nat.mul_comm]⟩

private theorem odd_not_pow_two (m : ℕ) (h : 0 < m) : ¬ ∃ k : ℕ, 2 * m + 1 = 2 ^ k := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => simp at hk <;> omega
  | succ k => rw [pow_succ] at hk; omega

private theorem near90_mersenne (n : ℕ) (hn : 0 < n) :
    cell rule90 n 1 = true ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let m := n / 2
    by_cases h : n = 2 * m
    · have hm : 0 < m := by omega
      rw [h, show (1 : ℤ) = 2 * 0 + 1 by decide, odd_place_even90]
      simp [odd_not_pow_two m hm]
    · have he : n = 2 * m + 1 := by dsimp [m] at *; omega
      by_cases hm : m = 0
      · have he' : n = 1 := by omega
        rw [he']
        constructor
        · intro _; exact ⟨1, rfl⟩
        · intro _; decide
      · obtain ⟨p, hp⟩ : ∃ p : ℕ, m = p + 1 := ⟨m - 1, by omega⟩
        have hmn : m < n := by omega
        have hmpos : 0 < m := by omega
        have hmid : cell rule90 m 0 = false := by rw [hp, mid90]
        rw [he, near90_odd, hmid, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, twice_is_pow_two]
        simpa [different] using ih m hmn hmpos

private theorem mid126_mersenne (n : ℕ) (hn : 0 < n) :
    cell rule126 n 0 = true ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  let m := n / 2
  by_cases h : n = 2 * m
  · have hm : 0 < m := by omega
    have hpair : cell rule126 (2 * m) 0 = false := by
      obtain ⟨p, hp⟩ : ∃ p : ℕ, m = p + 1 := ⟨m - 1, by omega⟩
      rw [hp]; exact (paired126 p).1
    simp only [h, hpair, Bool.false_eq_true, false_iff]
    exact odd_not_pow_two m hm
  · have he : n = 2 * m + 1 := by dsimp [m] at *; omega
    by_cases hm : m = 0
    · have he' : n = 1 := by omega
      rw [he']
      constructor
      · intro _; exact ⟨1, rfl⟩
      · intro _; decide
    · obtain ⟨p, hp⟩ : ∃ p : ℕ, m = p + 1 := ⟨m - 1, by omega⟩
      have hcenter : cell rule126 n 0 = cell rule90 m 1 := by rw [he, hp, odd_mid126]
      rw [hcenter, near90_mersenne m (by omega), he,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega, twice_is_pow_two]

end OMA.S_oeis_a267442

open OMA.S_oeis_a267442 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267442.main := by
  intro n hn
  have h : cell rule129 n 0 = !(cell rule126 n 0) := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    exact complement m 0
  have off (b : Bool) : (!b) = false ↔ b = true := by cases b <;> decide
  rw [h, off]
  exact mid126_mersenne n hn
