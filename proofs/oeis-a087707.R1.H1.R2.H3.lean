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

private def classes : List ℕ := [145, 334, 346, 460, 535, 649, 661, 850, 1117, 1306, 1318, 1432,
  1507, 1621, 1633, 1822, 2575, 2737, 2764, 2776, 2890, 2926, 2965, 3052,
  3079, 3091, 3241, 3280, 4195, 4384, 4510, 4699, 5167, 5356, 5482, 5671,
  5773, 5962, 6088, 6277, 6625, 6814, 6940, 7129, 7231, 7420, 7435, 7546,
  7624, 7735, 7750, 7939, 8203, 8392, 8518, 8707, 8893, 9082, 9208, 9397,
  9661, 9823, 9850, 9865, 9976, 10012, 10054, 10138, 10165, 10180, 10327, 10369,
  11281, 11323, 11470, 11485, 11512, 11596, 11638, 11674, 11785, 11800, 11827, 11989,
  12253, 12442, 12568, 12757, 12943, 13132, 13258, 13447, 13711, 13900, 13915, 14026,
  14104, 14215, 14230, 14419, 14521, 14710, 14836, 15025, 15373, 15562, 15688, 15877,
  15979, 16168, 16294, 16483, 16951, 17140, 17266, 17455, 18370, 18409, 18559, 18571,
  18598, 18685, 18724, 18760, 18874, 18886, 18913, 19075]

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a087707_R1_H1_R2.H3 := by
  intro n _ _ member
  let r := n % 19683
  let q := n / 19683
  have table : classes.all (fun r => decide ((f^[9] (r : ℚ)).den = 1 ∧ (r : ℚ) < f^[9] r)) = true := by
    decide +kernel
  have hit := of_decide_eq_true ((List.all_eq_true.mp table) r member)
  have decomp : n = r + 19683*q := (Nat.mod_add_div n 19683).symm
  have shifted : f^[9] (n : ℚ) = f^[9] (r : ℚ) + ((1953125*q : ℕ) : ℚ) := by
    calc
      _ = f^[9] ((r : ℚ) + ((19683*q : ℕ) : ℚ)) := congrArg (f^[9]) (by exact_mod_cast decomp)
      _ = _ := iterate_translate_pow 9 r q
  refine ⟨9, ?_, ?_⟩
  · rw [shifted, Rat.add_natCast_den]
    exact hit.1
  · have hn : (n : ℚ) = r + 19683*(q : ℚ) := by exact_mod_cast decomp
    rw [shifted, hn, Nat.cast_mul]
    push_cast
    linarith [hit.2, Nat.cast_nonneg (α := ℚ) q]
