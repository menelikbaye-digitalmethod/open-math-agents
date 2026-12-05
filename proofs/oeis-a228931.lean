import OMAStatements.S_oeis_a228931

/- Giovanni Artico's A228931, statement #19737 and first Lean proof #25587.
After the first digit, |z| is the small root of X² − qX + 1. Squaring
the root replaces its integer trace q by q² − 2. -/
namespace OMA.S_oeis_a228931

private lemma readMag {x : ℝ} {q : ℤ} (hx : 0 < |x|)
    (lo : ((q : ℝ) - 1/2) * |x| ≤ 1) (hi : 1 < ((q : ℝ) + 1/2) * |x|) :
    magnitude x = q := by
  rw [magnitude, round_eq_iff, Set.mem_Ico, le_div_iff₀ hx, div_lt_iff₀ hx]
  exact ⟨lo, hi⟩

private def valid (z : ℝ) := |z| < 1/2 ∧ (magnitude z : ℝ) * |z| = 1 + z^2

private lemma advance {z : ℝ} (h : valid z) :
    valid (step z) ∧ 0 < digit (step z) ∧ digit (step z) = digit z ^ 2 - 2 := by
  obtain ⟨small, eq⟩ := h
  have pos : 0 < z^2 := by
    apply sq_pos_of_ne_zero
    rintro rfl
    norm_num at eq
  have bound : z^2 < 1/2 := by nlinarith [sq_abs z, abs_nonneg z, mul_self_lt_mul_self (abs_nonneg z) small]
  have stepSq : step z = z^2 := by unfold step; linarith
  let q := magnitude z ^ 2 - 2
  have trace : (q : ℝ) * z^2 = 1 + (z^2)^2 := by
    dsimp [q]; push_cast
    linear_combination (congrArg (fun t : ℝ => t^2) eq) + (magnitude z : ℝ)^2 * (sq_abs z).symm
  have next : magnitude (z^2) = q := by
    apply readMag <;> rw [abs_of_pos pos]
    · exact pos
    · nlinarith [mul_pos pos (sub_pos.mpr bound)]
    · nlinarith [sq_nonneg (z^2)]
  rw [stepSq]
  have qpos : 0 < (q : ℝ) := pos_of_mul_pos_left (trace.symm ▸ by positivity) pos.le
  have dn : digit (z^2) = q := by simp [digit, pos.not_gt, next]
  refine ⟨⟨by simpa [abs_of_pos pos] using bound, by simpa [abs_of_pos pos, next] using trace⟩,
    dn ▸ (by exact_mod_cast qpos), ?_⟩
  rw [dn]
  unfold q digit
  split <;> ring

end OMA.S_oeis_a228931

open OMA.S_oeis_a228931 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228931.main := by
  let s := Real.sqrt 2
  have sq : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have lo : 141/100 < s := by nlinarith [Real.sqrt_nonneg 2]
  have hi : s < 142/100 := by nlinarith
  have x : residual 0 = s-1 := rfl
  have xp : 0 < residual 0 := by rw [x]; linarith
  have first : magnitude (residual 0) = 2 := by
    apply readMag <;> rw [abs_of_pos xp, x] <;> norm_num <;> linarith
  have y : residual 1 = 2*s-3 := by
    change step (residual 0) = _
    rw [step, first, abs_of_pos xp, x]; push_cast; ring
  have yn : residual 1 < 0 := by rw [y]; linarith
  have second : magnitude (residual 1) = 6 := by
    apply readMag <;> rw [abs_of_neg yn, y] <;> norm_num <;> linarith
  have invariant (k : ℕ) : valid (residual (k+1)) := by
    induction k with
    | zero =>
      unfold valid
      rw [Nat.zero_add, second, abs_of_neg yn, y]
      norm_num
      exact ⟨by linarith, by nlinarith⟩
    | succ k ih => exact (advance ih).1
  refine ⟨by simpa [a, digit, xp.not_gt] using first, by simp [a, digit, yn, second], ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (advance (invariant k)).2.1
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (advance (invariant k)).2.2
