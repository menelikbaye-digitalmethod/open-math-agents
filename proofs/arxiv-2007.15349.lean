import OMAStatements.S_arxiv_2007_15349

open OMA.S_arxiv_2007_15349

private theorem denom_pos {m : ℕ} (hm : 1 ≤ m) (j : ℕ) : 0 < denom m j := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  unfold denom
  positivity

private theorem reciprocal_concave {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (denom m j)⁻¹ * (denom m (j + 2))⁻¹ ≤ ((denom m (j + 1))⁻¹) ^ 2 := by
  rw [← mul_inv, inv_pow]
  apply (inv_le_inv₀ (mul_pos (denom_pos hm j) (denom_pos hm (j + 2)))
    (pow_pos (denom_pos hm (j + 1)) 2)).2
  let a : ℝ := j.factorial
  let b : ℝ := (m : ℝ) + j + 1
  let c : ℝ := (j : ℝ) + 1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hcb : c + 1 ≤ b := by dsimp [c, b]; linarith
  have hb : c + 1 ≤ b ^ 2 := by
    have hpos : 1 ≤ b := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hpos) (show 0 ≤ b by linarith)]
  have h0 : denom m j = a * (b - 1) := by simp [denom, a, b]
  have h1 : denom m (j + 1) = c * a * b := by
    simp [denom, a, b, c, Nat.factorial_succ, add_assoc]
  have h2 : denom m (j + 2) = (c + 1) * c * a * (b + 1) := by
    simp [denom, a, b, c, show j + 2 = (j + 1) + 1 by rfl, Nat.factorial_succ]
    ring
  rw [h0, h1, h2]
  have h : 0 ≤ a ^ 2 * c * (b ^ 2 - (c + 1)) :=
    mul_nonneg (mul_nonneg (sq_nonneg a) (by linarith)) (sub_nonneg.mpr hb)
  linarith only [h, show a * (b - 1) * ((c + 1) * c * a * (b + 1)) -
      (c * a * b) ^ 2 = a ^ 2 * c * (b ^ 2 - (c + 1)) by ring]

private theorem logconcave_mul {a b c x y z : ℝ}
    (h : a * c ≤ b ^ 2) (h' : x * z ≤ y ^ 2) (hz : 0 ≤ x * z) :
    (a * x) * (c * z) ≤ (b * y) ^ 2 := by
  calc
    _ = (a * c) * (x * z) := by ring
    _ ≤ b ^ 2 * y ^ 2 := mul_le_mul h h' hz (sq_nonneg _)
    _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15349.main := by
  intro m d hm hd
  let s : ℝ := ((m + d).factorial : ℝ) / (m - 1).factorial
  let l (j : ℕ) : ℝ := (d : ℝ) - 2 * j
  have hs : 0 < s := by
    exact div_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)
  have hpositive : ∀ j, 0 < coefficient m d j ↔ 2 * j < d := by
    intro j
    by_cases h : 2 * j < d
    · have hl : 0 < l j := by
        dsimp [l]
        have h' : (2 : ℝ) * j < d := by exact_mod_cast h
        linarith
      simp only [coefficient, h, iff_true]
      exact mul_pos (mul_pos (mul_pos hs hl) (inv_pos.mpr (denom_pos hm j)))
        (inv_pos.mpr (denom_pos hm (d - j)))
    · simp [coefficient, h]
  refine ⟨hpositive, ?_⟩
  intro j
  by_cases h : 2 * (j + 2) < d
  · have hleft : 2 * j < d := by omega
    have hmid : 2 * (j + 1) < d := by omega
    have hdiff1 : d - (j + 2) + 1 = d - (j + 1) := by omega
    have hdiff2 : d - (j + 2) + 2 = d - j := by omega
    have hA := reciprocal_concave hm j
    have hB := reciprocal_concave hm (d - (j + 2))
    rw [hdiff1, hdiff2, mul_comm] at hB
    have hC : (s * l j) * (s * l (j + 2)) ≤ (s * l (j + 1)) ^ 2 := by
      apply logconcave_mul (show s * s ≤ s ^ 2 by rw [pow_two])
      · have h_: l (j + 1) ^ 2 - l j * l (j + 2) = 4 := by simp [l, Nat.cast_add]; ring
        linarith
      · have hl (i : ℕ) (hi : 2 * i < d) : 0 ≤ l i := by
          have h' : (2 : ℝ) * i < d := by exact_mod_cast hi
          dsimp [l]; linarith
        exact mul_nonneg (hl j hleft) (hl (j + 2) h)
    have hCA := logconcave_mul hC hA (mul_nonneg (inv_nonneg.mpr (denom_pos hm j).le)
      (inv_nonneg.mpr (denom_pos hm (j + 2)).le))
    have hCAB := logconcave_mul hCA hB
      (mul_nonneg (inv_nonneg.mpr (denom_pos hm (d - j)).le)
        (inv_nonneg.mpr (denom_pos hm (d - (j + 2))).le))
    simpa only [coefficient, if_pos hleft, if_pos hmid, if_pos h, s, l] using hCAB
  · simpa [coefficient, h] using (sq_nonneg (coefficient m d (j + 1)))
