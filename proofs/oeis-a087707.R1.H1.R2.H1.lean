import OMAReductions.R_oeis_a087707_R1_H1_R2

open OMA.S_oeis_a087707

/-- Translation by a multiple of 3^j passes through j rounded
iterations, becoming a translation by the same multiple of 5^j. -/
private theorem iterate_translate_pow (j : ℕ) (x : ℚ) (q : ℕ) :
    f^[j] (x + ((3^j*q : ℕ) : ℚ)) = f^[j] x + ((5^j*q : ℕ) : ℚ) := by
  induction j generalizing x q with
  | zero => simp
  | succ j ih =>
    have step : f (x + ((3^(j+1)*q : ℕ) : ℚ)) = f x + ((3^j*(5*q) : ℕ) : ℚ) := by
      unfold f
      rw [Int.ceil_add_natCast]
      push_cast
      ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
    push_cast
    ring

private def classes : List ℕ := [49, 121, 130, 163, 175, 184, 256, 364, 373, 445, 499,
  688, 1279, 1468, 1522, 1594, 1603, 1711, 1783, 1792, 1804, 1837, 1846, 1918, 1993,
  2026, 2035, 2047, 2107, 2119, 2128, 2161]

theorem OMA.solution : OMA.R_oeis_a087707_R1_H1_R2.H1 := by
  intro n _ _ member
  let r := n % 2187
  let q := n / 2187
  have table : classes.all (fun r => decide ((f^[7] (r : ℚ)).den = 1 ∧ (r : ℚ) < f^[7] r)) = true := by
    decide +kernel
  have hit := of_decide_eq_true ((List.all_eq_true.mp table) r member)
  have decomp : n = r + 2187*q := (Nat.mod_add_div n 2187).symm
  have shifted : f^[7] (n : ℚ) = f^[7] (r : ℚ) + ((78125*q : ℕ) : ℚ) := by
    calc
      _ = f^[7] ((r : ℚ) + ((2187*q : ℕ) : ℚ)) := congrArg (f^[7]) (by exact_mod_cast decomp)
      _ = _ := iterate_translate_pow 7 r q
  refine ⟨7, ?_, ?_⟩
  · rw [shifted, Rat.add_natCast_den]
    exact hit.1
  · have hn : (n : ℚ) = r + 2187*(q : ℚ) := by exact_mod_cast decomp
    rw [shifted, hn, Nat.cast_mul]
    push_cast
    linarith [hit.2, Nat.cast_nonneg (α := ℚ) q]
