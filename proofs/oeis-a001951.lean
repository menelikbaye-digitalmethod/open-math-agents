import OMAStatements.S_oeis_a001951

-- Credit: @oh-meh (original proof).
-- Square the two real floor bounds together, then use integral arithmetic.
open OMA.S_oeis_a001951 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001951.main := by
  intro n
  use n
  let m := a n
  let x : ℝ := n * Real.sqrt 2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have l : (m : ℝ)^2 ≤ x^2 := pow_le_pow_left₀ (by positivity) (Nat.floor_le hx) 2
  have u : x^2 < ((m : ℝ)+1)^2 := pow_lt_pow_left₀ (Nat.lt_floor_add_one x) hx (by decide)
  rw [show x^2 = 2*(n:ℝ)^2 by dsimp [x]; rw [mul_pow,Real.sq_sqrt (by norm_num)]; ring] at l u
  norm_cast at l u
  change |((m*(m+1)/2 : ℕ):ℤ)-(n:ℤ)^2| ≤ (m/2:ℕ)
  rw [abs_le, ← Nat.cast_pow]
  have d := m.two_dvd_mul_add_one
  rw [show m*(m+1)=m^2+m by ring] at d ⊢
  ring_nf at u
  omega
