import OMAStatements.S_oeis_a248573

/-! Each row entry maps to the preceding row. Row 2 omits 1 because it already
appears in row 0. The union of the rows still contains every preimage of its entries. -/

open OMA.S_oeis_a248573 Function

private def shortcut (x : ℕ) := if Even x then x / 2 else (3 * x + 1) / 2
private def Listed (x : ℕ) := ∃ l, x ∈ row l

private theorem child_iff {x y : ℕ} : x ∈ children y ↔ shortcut x = y := by
  by_cases hy : y % 3 = 2 <;> simp [children, hy, shortcut, Nat.even_iff] <;> split <;> omega

private theorem row_next {k x : ℕ} :
    x ∈ row (k + 3) ↔ shortcut x ∈ row (k + 2) := by
  simp [row, List.mem_flatMap, child_iff]

private theorem parent {k x : ℕ} (hx : x ∈ row (k + 1)) : shortcut x ∈ row k := by
  match k with
  | 0 =>
    obtain rfl : x = 2 := by simpa [row] using hx
    decide
  | 1 =>
    obtain rfl : x = 4 := by simpa [row] using hx
    decide
  | k + 2 => exact row_next.mp hx

private theorem listed_step (x : ℕ) : Listed x ↔ Listed (shortcut x) := by
  constructor
  · rintro ⟨k, h⟩
    cases k with
    | zero =>
      obtain rfl : x = 1 := by simpa [row] using h
      exact ⟨1, by decide⟩
    | succ k => exact ⟨k, parent h⟩
  · rintro ⟨k, h⟩
    match k with
    | 0 =>
      have hy : shortcut x = 1 := by simpa [row] using h
      obtain rfl : x = 2 := by simpa [children] using child_iff.mpr hy
      exact ⟨1, by decide⟩
    | 1 =>
      have hy : shortcut x = 2 := by simpa [row] using h
      obtain rfl | rfl : x = 1 ∨ x = 4 := by simpa [children] using child_iff.mpr hy
      · exact ⟨0, by decide⟩
      · exact ⟨2, by decide⟩
    | k + 2 => exact ⟨k + 3, row_next.mpr h⟩

private theorem odd_shortcut {x : ℕ} (hx : ¬ Even x) :
    collatzStep (collatzStep x) = shortcut x ∧ shortcut (collatzStep x) = shortcut x := by
  have he : Even (3 * x + 1) := by rw [Nat.even_iff] at hx ⊢; omega
  simp [collatzStep, shortcut, hx, he]

private theorem listed_of_hit {k x : ℕ} (h : collatzStep^[k] x = 1) : Listed x := by
  induction k generalizing x with
  | zero => exact ⟨0, by simpa [row] using h⟩
  | succ k ih =>
    have hnext := ih (x := collatzStep x) h
    apply (listed_step x).mpr
    by_cases hx : Even x
    · simpa [shortcut, collatzStep, hx] using hnext
    · simpa only [(odd_shortcut hx).2] using (listed_step _).mp hnext

private theorem hit_of_row {k x : ℕ} (h : x ∈ row k) : ∃ j, collatzStep^[j] x = 1 := by
  induction k generalizing x with
  | zero => exact ⟨0, by simpa [row] using h⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih (parent h)
    by_cases hx : Even x
    · exact ⟨j + 1, by simpa [iterate_succ_apply, shortcut, collatzStep, hx] using hj⟩
    · exact ⟨j + 2, by simpa only [iterate_succ_apply, (odd_shortcut hx).1] using hj⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a248573.main := by
  constructor
  · intro h x hx
    obtain ⟨k, hk⟩ := h x (Nat.pos_of_ne_zero fun e => by simp [e] at hx)
    exact listed_of_hit hk
  · intro h x hx
    induction x using Nat.strong_induction_on with
    | h x ih =>
      rcases Nat.even_or_odd x with he | ho
      · obtain ⟨j, hj⟩ := ih (x / 2) (by omega) (by rw [Nat.even_iff] at he; omega)
        exact ⟨j + 1, by simpa [iterate_succ_apply, collatzStep, he] using hj⟩
      · obtain ⟨k, hk⟩ := h x ho
        exact hit_of_row hk
