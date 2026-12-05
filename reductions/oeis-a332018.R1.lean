import OMAStatements.S_oeis_a332018

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a332018_R1

open OMA.S_oeis_a332018

private def scale (n : ℕ) : ℕ := 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n

private theorem scale_dvd {n : ℕ} (hn : n ≠ 0) : scale n ∣ n := by
  have hc : Nat.Coprime 2 3 := by decide
  exact ((hc.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
    ((padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) hn).2 le_rfl)
    ((padicValNat_dvd_iff_le_of_ne_one (by decide : (3 : ℕ) ≠ 1) hn).2 le_rfl)

private theorem scale_ge {n e f : ℕ} (hn : n ≠ 0) (he : 2 ^ e ∣ n) (hf : 3 ^ f ∣ n) :
    2 ^ e * 3 ^ f ≤ scale n := by
  have he' := (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) hn).1 he
  have hf' := (padicValNat_dvd_iff_le_of_ne_one (by decide : (3 : ℕ) ≠ 1) hn).1 hf
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he')
    (Nat.pow_le_pow_right (by decide) hf')

private theorem remove_pos {n : ℕ} (hn : 0 < n) : 0 < removeTwoThree n := by
  change 0 < n / scale n
  exact Nat.div_pos (Nat.le_of_dvd hn (scale_dvd hn.ne')) (by unfold scale; positivity)

private theorem remove_lt {x n d : ℕ} (hd : 0 < d) (hs : d ≤ scale x) (hx : x < n * d) :
    removeTwoThree x < n := by
  change x / scale x < n
  exact (Nat.div_lt_iff_lt_mul (hd.trans_le hs)).2
    (hx.trans_le (Nat.mul_le_mul_left n hs))

private theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  unfold a
  split
  · exact remove_pos hn
  · exact remove_pos (by omega)

private theorem iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < a^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact step_pos ih

/-- The branch that only removes factors is decreasing, as are the coprime inputs for which
`5*n+1` is a multiple of 6 or 8. -/
private theorem step_lt {n : ℕ} (hn : 1 < n) (h₂ : n % 12 ≠ 5) (h₄ : n % 24 ≠ 23) : a n < n := by
  unfold a
  split
  next h =>
    rcases h with h | h
    · apply remove_lt (d := 2) (by decide) _ (by omega)
      simpa using (scale_ge (n := n) (e := 1) (f := 0) (by omega) (by omega) (by simp))
    · apply remove_lt (d := 3) (by decide) _ (by omega)
      simpa using (scale_ge (n := n) (e := 0) (f := 1) (by omega) (by simp) (by omega))
  next h =>
    by_cases h₃ : n % 3 = 1
    · apply remove_lt (d := 6) (by decide) _ (by omega)
      have hd2 : 2 ^ 1 ∣ 5 * n + 1 := by norm_num; omega
      have hd3 : 3 ^ 1 ∣ 5 * n + 1 := by norm_num; omega
      simpa using scale_ge (by omega) hd2 hd3
    · have hn₈ : n % 8 = 3 := by omega
      apply remove_lt (d := 8) (by decide) _ (by omega)
      have hd2 : 2 ^ 3 ∣ 5 * n + 1 := by norm_num; omega
      simpa using scale_ge (n := 5 * n + 1) (f := 0) (by omega) hd2 (by simp)

/-- Verify a finite basin by orbit certificates. The certificate need only return to a
previous value, and may pass through larger values before doing so. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 10000 → ∃ k m : ℕ, 0 < m ∧ a^[k + m] n = a^[k] n

/-- The inputs congruent to 5 modulo 12 have first multiplier approximately 5/2. It suffices
that each large input in this branch eventually comes back to or below its starting value. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → n % 12 = 5 → a^[2] n ≥ n →
  ∃ j : ℕ, 0 < j ∧ a^[j] n ≤ n

/-- The inputs congruent to 23 modulo 24 have first multiplier approximately 5/4. This branch
can have arbitrarily long initial growth, so the return time is allowed to depend on `n`. -/
def H3 : Prop := ∀ n : ℕ, 10000 < n → n % 24 = 23 → a^[2] n ≥ n →
  ∃ j : ℕ, 0 < j ∧ a^[j] n ≤ n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a332018.main := by
  intro h₁ h₂ h₃ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n ≤ 10000
    · exact h₁ n hn hsmall
    have hreturn : ∃ j : ℕ, 0 < j ∧ a^[j] n ≤ n := by
      by_cases htwo : a^[2] n < n
      · exact ⟨2, by decide, htwo.le⟩
      by_cases hres₂ : n % 12 = 5
      · exact h₂ n (by omega) hres₂ (le_of_not_gt htwo)
      by_cases hres₄ : n % 24 = 23
      · exact h₃ n (by omega) hres₄ (le_of_not_gt htwo)
      exact ⟨1, by decide, by simpa using (step_lt (by omega) hres₂ hres₄).le⟩
    obtain ⟨j, hj, hjn⟩ := hreturn
    rcases hjn.eq_or_lt with heq | hlt
    · exact ⟨0, j, hj, by simpa using heq⟩
    · obtain ⟨k, m, hm, hperiod⟩ := ih (a^[j] n) hlt (iterate_pos hn j)
      refine ⟨k + j, m, hm, ?_⟩
      rw [show k + j + m = (k + m) + j by omega, Function.iterate_add_apply,
        Function.iterate_add_apply a k j]
      exact hperiod

end OMA.R_oeis_a332018_R1
