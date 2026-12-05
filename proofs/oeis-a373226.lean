import OMAStatements.S_oeis_a373226

/-!
The five children of each occupied cell give the total mass bound. Reflecting
the parent coordinate exactly when the child offset is −1 accounts for the
boundary of a top-left even window under tripling. The two independent
reflections preserve the full finite figure at every level.
-/

namespace OMA.S_oeis_a373226

private def reflectX (f : ℤ → ℤ → ℕ) (x y : ℤ) := f (-x) y
private def reflectY (f : ℤ → ℤ → ℕ) (x y : ℤ) := f x (-y)

private theorem child_reflectX (u v : ℤ) (f : ℤ → ℤ → ℕ) :
    child u v (reflectX f) = reflectX (child (-u) v f) := by
  funext x y
  dsimp [child, reflectX]
  congr 1
  ring

private theorem child_reflectY (u v : ℤ) (f : ℤ → ℤ → ℕ) :
    child u v (reflectY f) = reflectY (child u (-v) f) := by
  funext x y
  dsimp [child, reflectY]
  congr 1
  ring

private theorem symmetryX (k : ℕ) (f : ℤ → ℤ → ℕ) :
    figureSum k (reflectX f) = figureSum k f := by
  induction k generalizing f with
  | zero => simp [figureSum, reflectX]
  | succ k ih =>
    simp only [figureSum, child_reflectX, ih, neg_neg, neg_zero]
    omega

private theorem symmetryY (k : ℕ) (f : ℤ → ℤ → ℕ) :
    figureSum k (reflectY f) = figureSum k f := by
  induction k generalizing f with
  | zero => simp [figureSum, reflectY]
  | succ k ih =>
    simp only [figureSum, child_reflectY, ih, neg_neg, neg_zero]
    omega

/-- The negative child offset tests the reflected parent interval. For an even
side 2m this exchanges the included boundary −m with the excluded boundary m. -/
private theorem boundary (n : ℕ) (x : ℤ) :
    ((-((3*n : ℕ) : ℤ) ≤ 2*(3*x-1) ∧ 2*(3*x-1) < ((3*n : ℕ) : ℤ)) ↔
        (-(n : ℤ) ≤ 2*(-x) ∧ 2*(-x) < (n : ℤ))) ∧
    ((-((3*n : ℕ) : ℤ) ≤ 2*(3*x) ∧ 2*(3*x) < ((3*n : ℕ) : ℤ)) ↔
        (-(n : ℤ) ≤ 2*x ∧ 2*x < (n : ℤ))) ∧
    ((-((3*n : ℕ) : ℤ) ≤ 2*(3*x+1) ∧ 2*(3*x+1) < ((3*n : ℕ) : ℤ)) ↔
        (-(n : ℤ) ≤ 2*x ∧ 2*x < (n : ℤ))) := by
  push_cast
  omega

private theorem scaleFigure (n k : ℕ) :
    figureSum (k+1) (square (3*n)) = 5 * figureSum k (square n) := by
  have mm : child (-1) (-1) (square (3*n)) = reflectX (reflectY (square n)) := by
    funext x y
    simp only [child, square, reflectX, reflectY, ← sub_eq_add_neg, (boundary n _).1]
  have mp : child (-1) 1 (square (3*n)) = reflectX (square n) := by
    funext x y
    simp only [child, square, reflectX, ← sub_eq_add_neg, (boundary n _).1, (boundary n _).2.2]
  have zz : child 0 0 (square (3*n)) = square n := by
    funext x y
    simp only [child, square, add_zero, (boundary n _).2.1]
  have pm : child 1 (-1) (square (3*n)) = reflectY (square n) := by
    funext x y
    simp only [child, square, reflectY, ← sub_eq_add_neg, (boundary n _).2.2, (boundary n _).1]
  have pp : child 1 1 (square (3*n)) = square n := by
    funext x y
    simp only [child, square, (boundary n _).2.2]
  rw [figureSum, mm, mp, zz, pm, pp]
  simp only [symmetryX, symmetryY]
  omega

theorem tripling_holds : tripling := by
  intro n
  by_cases hn : n = 0
  · subst n
    decide
  · have h : Nat.clog 3 (3*n) = Nat.clog 3 n + 1 := by
      rw [Nat.clog_of_one_lt (by decide) (by omega : 1 < 3*n)]
      congr 2
      omega
    simpa only [a, h] using scaleFigure n (Nat.clog 3 n)

/-- At the exact enclosing powers the entire figure is counted. -/
theorem full_square (k : ℕ) : a (3^k) = 5^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ', tripling_holds, ih, pow_succ']

private theorem figureBound (k : ℕ) (f : ℤ → ℤ → ℕ) (hf : ∀ x y, f x y ≤ 1) :
    figureSum k f ≤ 5^k := by
  induction k generalizing f with
  | zero => exact hf 0 0
  | succ k ih =>
    have h (u v : ℤ) : figureSum k (child u v f) ≤ 5^k := ih _ (fun x y => hf _ _)
    simp only [figureSum, pow_succ]
    linarith only [h (-1) (-1), h (-1) 1, h 0 0, h 1 (-1), h 1 1]

theorem enclosing_bound (n : ℕ) : a n ≤ 5^(Nat.clog 3 n) := by
  apply figureBound
  intro x y
  unfold square
  split <;> decide

open Filter Asymptotics

theorem growth_holds : growth := by
  apply isBigO_iff.mpr
  refine ⟨5, eventually_atTop.2 ⟨2, fun n hn => ?_⟩⟩
  let k := (Nat.clog 3 n).pred
  have hk : Nat.clog 3 n = k+1 := by
    have := Nat.clog_pos (by decide : 1 < 3) (by omega : 1 < n)
    dsimp [k]
    omega
  have hnat : 3^k < n := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have hr : (3 : ℝ)^k ≤ (n : ℝ) := by exact_mod_cast hnat.le
  have he : (0 : ℝ) ≤ Real.logb 3 5 := (Real.logb_pos (by norm_num) (by norm_num)).le
  have hp : (5 : ℝ)^k ≤ (n : ℝ)^Real.logb 3 5 := calc
    (5 : ℝ)^k = ((3 : ℝ)^k)^Real.logb 3 5 := by
      rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hr he
  have ha : (a n : ℝ) ≤ 5^(k+1) := by exact_mod_cast hk ▸ enclosing_bound n
  rw [pow_succ] at ha
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ a n by positivity),
    abs_of_nonneg (Real.rpow_nonneg (show (0 : ℝ) ≤ n by positivity) _)]
  linarith

theorem listed_witness : a 3 = 5 ∧ holladayUlam 1 = 1 := by decide

theorem shifted_witness : a 17 = 49 ∧ holladayUlam 9 = 57 := by decide

theorem oddTerms_fails : ¬ oddTerms := by
  intro h
  have he := h 1
  change a 3 = holladayUlam 1 at he
  rw [listed_witness.1, listed_witness.2] at he
  contradiction

theorem mixed_verdict : growth ∧ tripling ∧ ¬ oddTerms :=
  ⟨growth_holds, tripling_holds, oddTerms_fails⟩

end OMA.S_oeis_a373226

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373226.main) := by
  rintro ⟨_, _, h⟩
  exact OMA.S_oeis_a373226.mixed_verdict.2.2 h
