import OMAReductions.R_mse_5100758_R1

-- Reduction mse-5100758.R1.H1.R1 of step mse-5100758.R1.H1
-- Credit: @Alewawa

namespace OMA.R_mse_5100758_R1_H1_R1

open Real

private noncomputable def phase (n : ℕ) : ℝ := (n : ℝ) ^ n / (2 * π)

/-- The fractional parts cross the midpoint upwards at arbitrarily late adjacent indices. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    Int.fract (phase n) < 1 / 2 ∧ 1 / 2 ≤ Int.fract (phase (n + 1))

/-- At each fixed error scale, simultaneous approximation from below at `n`
and from strictly above at `n + 1` eventually becomes impossible. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k l : ℤ,
    ¬ (0 ≤ phase n - (k : ℝ) ∧
      (n : ℝ) * (phase n - (k : ℝ)) ≤ (B : ℝ) ∧
      0 < (l : ℝ) - phase (n + 1) ∧
      ((n + 1 : ℕ) : ℝ) * ((l : ℝ) - phase (n + 1)) ≤ (B : ℝ))

private lemma digit_of_bounds (n B : ℕ)
    (hlo : (B : ℝ) ≤ (n : ℝ) * Int.fract (phase n))
    (hhi : (n : ℝ) * Int.fract (phase n) < (n : ℝ) - (B : ℝ)) :
    let d := ⌊(n : ℝ) ^ (n + 1) / (2 * π)⌋ % (n : ℤ)
    (B : ℤ) ≤ min d ((n : ℤ) - 1 - d) := by
  let x := (n : ℝ) * Int.fract (phase n)
  have hsplit : ⌊(n : ℝ) ^ (n + 1) / (2 * π)⌋ =
      ⌊x⌋ + (n : ℤ) * ⌊phase n⌋ := by
    rw [← Int.floor_add_intCast]
    congr 1
    push_cast
    rw [show (n : ℝ) ^ (n + 1) / (2 * π) = (n : ℝ) * phase n by
      unfold phase
      rw [pow_succ]
      ring]
    dsimp only [x, Int.fract]
    ring
  have hleft : (B : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by simpa [x] using hlo)
  have hright : ⌊x⌋ < (n : ℤ) - (B : ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    exact hhi
  have hnonneg : 0 ≤ ⌊x⌋ := (Int.natCast_nonneg B).trans hleft
  have hlt : ⌊x⌋ < (n : ℤ) := by omega
  dsimp only
  rw [hsplit, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hnonneg hlt]
  exact le_min hleft (by omega)

theorem main : H1 → H2 → OMA.R_mse_5100758_R1.H1 := by
  intro hCross hApprox B
  obtain ⟨N, hN⟩ := hApprox B
  obtain ⟨n, hn, hlow, hhigh⟩ := hCross (max N (2 * B + 2))
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnB : 2 * B + 2 ≤ n := (le_max_right _ _).trans hn
  have hnTwo : 2 ≤ n := by omega
  have hNextTwo : 2 ≤ n + 1 := by omega
  have hsize : 2 * (B : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hnB
  have hsize' : 2 * (B : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * B + 2 ≤ n + 1 by omega)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hNextNonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  by_cases hleft : (B : ℝ) ≤ (n : ℝ) * Int.fract (phase n)
  · refine ⟨n, hnTwo, digit_of_bounds n B hleft ?_⟩
    linarith [mul_le_mul_of_nonneg_left hlow.le hn0]
  by_cases hright : ((n + 1 : ℕ) : ℝ) * Int.fract (phase (n + 1)) <
      ((n + 1 : ℕ) : ℝ) - (B : ℝ)
  · refine ⟨n + 1, hNextTwo, digit_of_bounds (n + 1) B ?_ hright⟩
    linarith [mul_le_mul_of_nonneg_left hhigh hNextNonneg]
  exfalso
  apply hN n hnN ⌊phase n⌋ (⌊phase (n + 1)⌋ + 1)
  refine ⟨Int.fract_nonneg _, (lt_of_not_ge hleft).le, ?_, ?_⟩
  · push_cast
    linarith [Int.lt_floor_add_one (phase (n + 1))]
  · push_cast
    have he : (⌊phase (n + 1)⌋ : ℝ) + 1 - phase (n + 1) =
        1 - Int.fract (phase (n + 1)) := by
      rw [Int.fract]
      ring
    rw [he, mul_sub, mul_one]
    have hscaled := le_of_not_gt hright
    push_cast at hscaled
    linarith

end OMA.R_mse_5100758_R1_H1_R1
