import OMAStatements.S_oeis_a141492

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a141492_R1

/-- A uniform remainder bound for the first two terms of the reciprocal exponential. -/
def H1 : Prop :=
  ∀ x : ℝ, 0 < x →
    0 ≤ 1 / (Real.exp x - 1) - 1 / x + 1 / 2 ∧
    1 / (Real.exp x - 1) - 1 / x + 1 / 2 < x / 12

/-- One-sided separation of reciprocal log 10 from rationals on the restricted decimal grid. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ k : ℤ,
    0 < ((n : ℝ) / (10 : ℝ) ^ n) * (2 * (k : ℝ) + 1) - 2 / Real.log 10 →
    Real.log 10 / 6 * ((n : ℝ) / (10 : ℝ) ^ n) ^ 2 ≤
      ((n : ℝ) / (10 : ℝ) ^ n) * (2 * (k : ℝ) + 1) - 2 / Real.log 10

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a141492.main := by
  intro hanalytic harith n hn
  let d : ℝ := (n : ℝ) / (10 : ℝ) ^ n
  let x : ℝ := Real.log 10 * d
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < d := by dsimp [d]; positivity
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hx : 0 < x := mul_pos hl hd
  have hrec : 1 / x = (10 : ℝ) ^ n / (Real.log 10 * n) := by
    dsimp [x, d]
    field_simp
  have hscaled : 2 / Real.log 10 = d * (2 / x) := by
    dsimp [x]
    field_simp
  have hexp : ((10 : ℝ) ^ n) ^ (1 / (10 : ℝ) ^ n) = Real.exp x := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    congr 1
    dsimp [x, d]
    ring
  rw [OMA.S_oeis_a141492.a, hexp, ← hrec]
  obtain ⟨hlower, hupper⟩ := hanalytic x hx
  apply le_antisymm
  · let k : ℤ := ⌊1 / x - 1 / 2⌋ + 1
    by_contra! hcross
    have hk : k ≤ ⌊1 / (Real.exp x - 1)⌋ := by
      dsimp [k]
      omega
    have hkupper : (k : ℝ) ≤ 1 / (Real.exp x - 1) := Int.le_floor.mp hk
    have hklower : 1 / x - 1 / 2 < (k : ℝ) := by
      simpa [k] using Int.lt_floor_add_one (1 / x - 1 / 2)
    have hpos : 0 < (2 * (k : ℝ) + 1) - 2 / x := by
      rw [show 2 / x = 2 * (1 / x) by ring]
      linarith
    have hsmall : (2 * (k : ℝ) + 1) - 2 / x < x / 6 := by
      rw [show 2 / x = 2 * (1 / x) by ring]
      linarith
    have hpositive : 0 < d * (2 * (k : ℝ) + 1) - 2 / Real.log 10 := by
      rw [hscaled, ← mul_sub]
      exact mul_pos hd hpos
    have hsep : Real.log 10 / 6 * d ^ 2 ≤ d * (2 * (k : ℝ) + 1) - 2 / Real.log 10 :=
      harith n hn k hpositive
    rw [hscaled, ← mul_sub] at hsep
    have hbound := mul_lt_mul_of_pos_left hsmall hd
    have hfactor : d * (x / 6) = Real.log 10 / 6 * d ^ 2 := by dsimp [x]; ring
    exact (not_lt_of_ge hsep) (hfactor ▸ hbound)
  · exact Int.floor_mono (by linarith)

end OMA.R_oeis_a141492_R1
