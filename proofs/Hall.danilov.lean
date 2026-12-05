import FormalConjectures.Wikipedia.Hall

-- Problem: Hall's conjecture — danilov
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/Hall.lean:77 (declaration Hall.danilov)
-- Credit: @Genbox (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Original proof by @Genbox; this shortening simplifies real-power normalization and
denominator clearing.

Danilov: the identity `(z²+6z+4)³ - (z²+1)(z²+9z+19)² = -27(2z+11)` evaluated along the
solutions of `z² + 1 = 5w²` gives `|y² - x³| = O(√x)` infinitely often. -/

lemma pell (N : ℕ) : ∃ z w : ℕ, N < z ∧ z ^ 2 + 1 = 5 * w ^ 2 := by
  induction N with
  | zero => exact ⟨2, 1, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨z, w, hz, h⟩ := ih
    exact ⟨9 * z + 20 * w, 4 * z + 9 * w, by omega, by nlinarith⟩

theorem OMA.solution : type_of% @Hall.danilov := by
  intro δ hδ ⟨C, hC, hH⟩
  obtain ⟨N, hN⟩ := (((tendsto_rpow_atTop (by linarith : 0 < 2 * δ)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (3375 * 13 / C)).exists_forall_of_atTop
  obtain ⟨z, w, hz, hzw⟩ := pell N
  have hk : ((25 * w * (z ^ 2 + 9 * z + 19) : ℤ)) ^ 2 - (5 * (z ^ 2 + 6 * z + 4) : ℤ) ^ 3 =
      3375 * (2 * z + 11) := by
    linear_combination (-125 * ((z : ℤ) ^ 2 + 9 * z + 19) ^ 2) *
      (by exact_mod_cast hzw : (z : ℤ) ^ 2 + 1 = 5 * w ^ 2)
  have hlt := hH _ _ (show ((25 * w * (z ^ 2 + 9 * z + 19) : ℤ)) ^ 2 ≠ (5 * (z ^ 2 + 6 * z + 4) : ℤ) ^ 3 by
    intro h; rw [h, sub_self] at hk; omega)
  rw [hk] at hlt
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hlt
  push_cast at hlt
  have hz1 : (1 : ℝ) ≤ z := by norm_cast; omega
  have e : ((z : ℝ) ^ 2) ^ (2⁻¹ + δ) = z * (z : ℝ) ^ (2 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [mul_add]
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  have h4 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hC).mp (hN z hz.le))
    (Nat.cast_nonneg (α := ℝ) z)
  dsimp at h4
  have hp : ((z : ℝ) ^ 2) ^ (2⁻¹ + δ) ≤ (5 * ((z : ℝ) ^ 2 + 6 * z + 4)) ^ (2⁻¹ + δ) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
  rw [e] at hp
  nlinarith [mul_le_mul_of_nonneg_left hp hC.le]
