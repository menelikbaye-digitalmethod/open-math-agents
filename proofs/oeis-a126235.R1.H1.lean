import OMAReductions.R_oeis_a126235_R1

-- Step oeis-a126235.R1.H1: hypothesis H1 of reduction oeis-a126235.R1
-- Credit: @mburv
-- Bridge: Nat.log 2 ((2(n+1))/3) = ⌊logb 2 (2(n+1)/3)⌋ for n ≥ 2.

open Real

private lemma log_bridge (n : ℕ) (hn : 2 ≤ n) :
    ((Nat.log 2 (2 * (n + 1) / 3) : ℕ) : ℤ) =
      ⌊Real.logb 2 (2 * (n + 1) / 3)⌋ := by
  set x : ℝ := ((2 * (n + 1) : ℕ) : ℝ) / (3 : ℕ)
  have hx1 : (1 : ℝ) ≤ x := by
    have hn' : 3 ≤ n + 1 := Nat.succ_le_succ hn
    have h6 : 6 ≤ 2 * (n + 1) := by
      simpa using Nat.mul_le_mul_left 2 hn'
    have h6r : (6 : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by exact_mod_cast h6
    dsimp [x]
    have hpos : (0 : ℝ) < 3 := by norm_num
    rw [le_div_iff₀ hpos]
    linarith
  have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx1
  have hfl : ⌊x⌋₊ = 2 * (n + 1) / 3 :=
    Nat.floor_div_eq_div (K := ℝ) (2 * (n + 1)) 3
  have hlog : ⌊logb ((2 : ℕ) : ℝ) x⌋ = (Nat.log 2 ⌊x⌋₊ : ℤ) := by
    rw [floor_logb_natCast (b := 2) hx0, Int.log_of_one_le_right (2 : ℕ) hx1]
  have hxeq : (2 * (n + 1) / 3 : ℝ) = x := by
    dsimp [x]
    push_cast
    rfl
  calc
    ((Nat.log 2 (2 * (n + 1) / 3) : ℕ) : ℤ)
        = Nat.log 2 ⌊x⌋₊ := by rw [hfl]
    _ = ⌊logb ((2 : ℕ) : ℝ) x⌋ := hlog.symm
    _ = ⌊logb (2 : ℝ) x⌋ := by simp
    _ = ⌊logb 2 (2 * (n + 1) / 3)⌋ := by rw [hxeq]

theorem OMA.solution : OMA.R_oeis_a126235_R1.H1 := by
  intro h n hn
  obtain ⟨hex, hmin⟩ := h n hn
  refine ⟨hex, fun T hT => ?_⟩
  rw [hmin T hT, log_bridge n hn]
