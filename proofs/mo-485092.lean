import OMAStatements.S_mo_485092
import Mathlib

/-! Colour a natural number by the parity of its position under an irrational rotation.
For a fixed progression subtract the closest even integer from its real step. A run
of one colour then stays in a single unit interval, which bounds its length. -/

private lemma run_bound (x t : ℝ) (ht : |t| ≤ 1) (N : ℕ)
    (mono : ∀ k ≤ N, (⌊x + k * t⌋ : ℤ) % 2 = ⌊x⌋ % 2) :
    |(N : ℝ) * t| < 1 := by
  have fixed (k : ℕ) (hk : k ≤ N) : ⌊x + k * t⌋ = ⌊x⌋ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := ih (by omega)
      have hm := mono (k+1) hk
      obtain ⟨lo, hi⟩ := abs_le.mp ht
      have l : x + (↑(k+1 : ℕ) : ℝ)*t ≤ (x + k*t) + 1 := by push_cast; linarith
      have r : x + k*t ≤ (x + (↑(k+1 : ℕ) : ℝ)*t) + 1 := by push_cast; linarith
      have hl := Int.floor_le_floor l
      have hr := Int.floor_le_floor r
      rw [Int.floor_add_one, h] at hl
      rw [Int.floor_add_one, h] at hr
      omega
  have h := fixed N le_rfl
  have h1 := Int.floor_le (x + N*t)
  have h2 := Int.lt_floor_add_one (x + N*t)
  rw [h] at h1 h2
  exact abs_lt.mpr ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485092.main) := by
  intro claim
  let colour (n : ℕ) : ℤ := ⌊(n : ℝ) * Real.sqrt 2⌋ % 2
  obtain ⟨d, hd, runs⟩ := claim {n | colour n = 0}
  let z := round ((d : ℝ) * Real.sqrt 2 / 2)
  let t := (d : ℝ) * Real.sqrt 2 - 2 * (z : ℝ)
  have ht : |t| ≤ 1 := by
    have h := abs_le.mp (abs_sub_round ((d : ℝ)*Real.sqrt 2/2))
    exact abs_le.mpr ⟨by dsimp [t,z]; linarith [h.1], by dsimp [t,z]; linarith [h.2]⟩
  have hn : t ≠ 0 := by
    have h := (irrational_sqrt_two.natCast_mul hd.ne').ne_int (2*z)
    push_cast at h
    exact fun e => h (sub_eq_zero.mp e)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / |t|)
  have enoughLength := (div_lt_iff₀ (abs_pos.mpr hn)).mp hN
  obtain ⟨a, ha⟩ : ∃ a, ∀ k ≤ N, colour (a + k*d) = colour a := by
    rcases runs with run | run <;> obtain ⟨a, h⟩ := run (N+1) <;> refine ⟨a, fun k hk => ?_⟩
    · have h0 : colour (a + 0*d) = 0 := h 0 (by omega)
      have hk' : colour (a+k*d) = 0 := h k (by omega)
      simpa using hk'.trans h0.symm
    · have h0 : colour (a + 0*d) ≠ 0 := h 0 (by omega)
      have hk' : colour (a+k*d) ≠ 0 := h k (by omega)
      simp only [zero_mul, add_zero] at h0
      dsimp [colour] at h0 hk' ⊢
      omega
  have hb := run_bound ((a:ℝ)*Real.sqrt 2) t ht N (by
    intro k hk
    have eqn : (↑(a+k*d) : ℝ)*Real.sqrt 2 =
        ((a:ℝ)*Real.sqrt 2 + k*t) + ((2*((k:ℤ)*z) : ℤ) : ℝ) := by
      push_cast
      dsimp [t]
      ring
    have h := ha k hk
    unfold colour at h
    rw [eqn, Int.floor_add_intCast] at h
    omega)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)] at hb
  linarith
