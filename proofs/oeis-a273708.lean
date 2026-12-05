import OMAStatements.S_oeis_a273708

open OMA.S_oeis_a273708

theorem OMA.solution : type_of% @OMA.S_oeis_a273708.main := by
  -- Outside the new square, all five input cells are exterior cells.
  have update (r t : ℕ) (x y : ℤ) :
      stage r (t + 1) x y = bit r (stage r t x y) (stage r t (x - 1) y)
        (stage r t (x + 1) y) (stage r t x (y - 1)) (stage r t x (y + 1)) := by
    change cell (t+1) (background r (t+1)) (fill (t+1) fun i j =>
      bit r (stage r t i j) (stage r t (i-1) j) (stage r t (i+1) j)
        (stage r t i (j-1)) (stage r t i (j+1))) x y = _
    unfold cell fill
    split_ifs with h
    · simp (disch := omega) [Vector.get]
    · simp (disch := omega) only [stage, cell, dif_neg]
      cases bg : background r t <;> simp [bit, background, bg]
  have O : ∀ l r d u, bit 873 true l r d u = bit 889 true l r d u := by decide
  have T : ∀ c, bit 873 c true true true true = true ∧ bit 889 c true true true true = true := by decide
  have C : ∀ k x y, stage 873 (k + 2) x y = stage 889 (k + 2) x y ∧
      ((x + y - (k + 2 : ℕ)) % 2 ≠ 0 → stage 873 (k + 2) x y = true) := fun k => by
    induction k with
    | zero =>
      intro x y
      by_cases h : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2
      · obtain ⟨h₀, h₁, h₂, h₃⟩ := h
        interval_cases x <;> interval_cases y <;> decide
      · simp (disch := omega) only [stage, cell, dif_neg]
        exact ⟨by decide, fun _ => by decide⟩
    | succ k ih =>
      intro x y
      simp only [update 873 (k + 2), update 889 (k + 2), fun i j => (ih i j).1.symm]
      by_cases p : (x + y - (k + 2 : ℕ)) % 2 = 0
      · simp [(ih (x - 1) y).2 (by omega), (ih (x + 1) y).2 (by omega),
          (ih x (y - 1)).2 (by omega), (ih x (y + 1)).2 (by omega), T]
      · rw [(ih x y).2 p]
        exact ⟨O _ _ _ _, fun _ => by omega⟩
  have E (k : ℕ) : stage 873 (k + 2) = stage 889 (k + 2) :=
    funext fun x => funext fun y => (C k x y).1
  rintro (_ | _ | n)
  · decide
  · decide
  · have ht : 2 ^ (n + 2) - 1 = 2 ^ (n + 2) - 3 + 2 := by
      have := Nat.two_pow_pos n
      simp only [pow_add]
      omega
    simp only [a, sampled, total, ← stage.eq_def]
    rw [ht, E]
