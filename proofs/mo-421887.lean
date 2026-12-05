import OMAStatements.S_mo_421887
open Real

private def bump (v : ℚ) : ℚ := min v (1 / 2) * (1 - min v (1 / 2))
private def msq (a b : ℚ) : ℚ := max (a ^ 2) (b ^ 2)
private def b₃ (l h : ℚ) : ℚ := h * msq (3 - 4 * h) (3 - 4 * l)
private def b₄ (l h : ℚ) : ℚ := 4 * bump (msq (1 - 2 * h) (1 - 2 * l))
private def upper (l h : ℚ) : ℚ := 64 * h ^ 2 * (1 - l) * bump (4 * b₃ l h * bump (b₄ l h))

private def covers (l h : ℚ) : ℕ → Bool
  | 0 => decide (upper l h < 3 / 2)
  | n + 1 => decide (upper l h < 3 / 2) || (covers l ((l + h) / 2) n && covers ((l + h) / 2) h n)

private lemma bump_le {p : ℝ} {v : ℚ} (hp : p ≤ v) : p * (1 - p) ≤ bump v := by
  unfold bump; push_cast
  rcases le_total (v : ℝ) (1 / 2) with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith [sq_nonneg (p - 1 / 2)]

private lemma msq_le {z : ℝ} {c d : ℚ} (hc : (c : ℝ) ≤ z) (hd : z ≤ d) : z ^ 2 ≤ msq c d := by
  unfold msq; push_cast
  rcases le_total 0 z with hz | hz
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

private lemma covers_sound {l h : ℚ} (n : ℕ) (hc : covers l h n = true) {x : ℝ}
    (h1 : (l : ℝ) ≤ x) (h2 : x ≤ h) :
    ∃ l' h' : ℚ, (l' : ℝ) ≤ x ∧ x ≤ h' ∧ upper l' h' < 3 / 2 := by
  induction n generalizing l h with
  | zero => exact ⟨l, h, h1, h2, of_decide_eq_true hc⟩
  | succ n ih =>
    simp only [covers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with hc | ⟨hl, hr⟩
    · exact ⟨l, h, h1, h2, hc⟩
    · rcases le_total x (((l + h) / 2 : ℚ) : ℝ) with hm | hm
      · exact ih hl h1 hm
      · exact ih hr hm h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1600000 in
private lemma covers_unit : covers 0 1 11 = true := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_421887.main := by
  intro t x ht
  dsimp only
  set s := sin x ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := by nlinarith [sin_sq_add_cos_sq x, sq_nonneg (cos x)]
  obtain ⟨l, h, hl, hh, hlt⟩ := covers_sound 11 covers_unit (by simpa using hs0) (by simpa using hs1)
  have h2x : sin (2 * x) ^ 2 = 4 * s * (1 - s) := by
    rw [sin_two_mul]; linear_combination 4 * s * sin_sq_add_cos_sq x
  have h3x : sin (3 * x) ^ 2 = s * (3 - 4 * s) ^ 2 := by
    rw [sin_three_mul]; dsimp [s]; ring
  have h4x : sin (4 * x) ^ 2 = 4 * (1 - 2 * s) ^ 2 * (1 - (1 - 2 * s) ^ 2) := by
    have : sin (4 * x) ^ 2 = 4 * sin (2 * x) ^ 2 * (1 - sin (2 * x) ^ 2) := by
      rw [show 4 * x = 2 * (2 * x) by ring, sin_two_mul]
      linear_combination 4 * sin (2 * x) ^ 2 * sin_sq_add_cos_sq (2 * x)
    rw [this, h2x]; ring
  set p := 4 * t * (1 - t) * sin (4 * x) ^ 2
  set u := 4 * sin (3 * x) ^ 2 * (p * (1 - p))
  have hp0 : 0 ≤ p := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)) (sq_nonneg _)
  have hp1 : p ≤ 1 := by
    have : sin (4 * x) ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq (4 * x), sq_nonneg (cos (4 * x))]
    nlinarith [sq_nonneg (2 * t - 1)]
  have hp_le : p ≤ b₄ l h := by
    have h4le : sin (4 * x) ^ 2 ≤ b₄ l h := by
      unfold b₄; push_cast; rw [h4x]
      linarith [bump_le (msq_le (z := 1 - 2 * s) (c := 1 - 2 * h) (d := 1 - 2 * l) (by push_cast; linarith) (by push_cast; linarith))]
    nlinarith [sq_nonneg (2 * t - 1), sq_nonneg (sin (4 * x))]
  have hc_le : sin (3 * x) ^ 2 ≤ b₃ l h := by
    unfold b₃; push_cast; rw [h3x]
    exact mul_le_mul hh (msq_le (c := 3 - 4 * h) (d := 3 - 4 * l) (by push_cast; linarith) (by push_cast; linarith))
      (sq_nonneg _) (hs0.trans hh)
  have hu_le : u ≤ ((4 * b₃ l h * bump (b₄ l h) : ℚ) : ℝ) := by
    push_cast
    have := mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by norm_num : (0 : ℝ) ≤ 4))
      (bump_le hp_le) (mul_nonneg hp0 (sub_nonneg.mpr hp1)) (by nlinarith [sq_nonneg (sin (3 * x))])
    linarith
  have hu0 : 0 ≤ u := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg hp0 (sub_nonneg.mpr hp1))
  have hu1 : u ≤ 1 := by
    have : sin (3 * x) ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq (3 * x), sq_nonneg (cos (3 * x))]
    nlinarith [sq_nonneg (2 * p - 1), sq_nonneg (sin (3 * x))]
  have hLHS : 256 * t * (1 - t) * (1 - p) * (1 - 4 * (1 - p) * (1 - (1 - p)) * sin (3 * x) ^ 2) *
      (sin x * sin (2 * x) * sin (3 * x) * sin (4 * x)) ^ 2 =
      64 * s ^ 2 * (1 - s) * (u * (1 - u)) := by
    have : (sin x * sin (2 * x) * sin (3 * x) * sin (4 * x)) ^ 2 =
        s * sin (2 * x) ^ 2 * sin (3 * x) ^ 2 * sin (4 * x) ^ 2 := by dsimp [s]; ring
    rw [this, h2x]; dsimp [u, p]; ring
  rw [hLHS]
  refine lt_of_le_of_lt ?_ (by simpa using (Rat.cast_lt (K := ℝ)).mpr hlt : (upper l h : ℝ) < 3 / 2)
  unfold upper; push_cast
  have hA : 64 * s ^ 2 * (1 - s) ≤ 64 * (h : ℝ) ^ 2 * (1 - l) := by
    linarith [mul_le_mul (show s ^ 2 ≤ (h : ℝ) ^ 2 by nlinarith) (show 1 - s ≤ 1 - (l : ℝ) by linarith)
      (by linarith) (sq_nonneg (h : ℝ))]
  exact mul_le_mul hA (bump_le hu_le) (mul_nonneg hu0 (sub_nonneg.mpr hu1)) (by nlinarith [sq_nonneg (h : ℝ)])
