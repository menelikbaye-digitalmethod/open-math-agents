import OMAStatements.S_mo_449447
import Mathlib

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449447.main) := by
  intro h
  let u : MvPolynomial (Fin 2) ℝ := X 1 - X 0
  let P : MvPolynomial (Fin 2) ℝ := (X 0 - u ^ 3) ^ 2 + u ^ 2
  have ev (x : Fin 2 → ℝ) : eval x P =
      (x 0 - (x 1 - x 0) ^ 3) ^ 2 + (x 1 - x 0) ^ 2 := by simp [P, u]
  have hc : ∀ b : ℝ, ∃ R : ℝ, ∀ x : Fin 2 → ℝ,
      (∃ i, R ≤ |x i|) → b ≤ eval x P := by
    intro b
    let s := |b| + 1
    have hs : 0 ≤ s := by dsimp [s]; positivity
    refine ⟨s^3 + 2*s + 1, ?_⟩
    rintro x ⟨i, hi⟩
    rw [ev]
    by_contra! hf
    let z := x 1 - x 0
    let w := x 0 - z^3
    change w^2 + z^2 < b at hf
    have bound (a : ℝ) (ha : a^2 < b) : |a| ≤ s := by
      dsimp [s]
      nlinarith [sq_nonneg (|a| - 1), sq_abs a, le_abs_self b]
    have hz := bound z (by nlinarith [sq_nonneg w])
    have hw := bound w (by nlinarith [sq_nonneg z])
    have h0 : |x 0| ≤ s + s^3 := by
      rw [show x 0 = w + z^3 by simp [w]]
      exact (abs_add_le _ _).trans (by rw [abs_pow]; gcongr)
    have h1 : |x 1| ≤ s + (s+s^3) := by
      rw [show x 1 = z + x 0 by simp [z]]
      exact (abs_add_le _ _).trans (add_le_add hz h0)
    fin_cases i <;> simp at hi <;> linarith
  obtain ⟨c, hpos, b, hb⟩ := h 2 (by decide) P hc
  let t := max 1 ((|b| + 2) / c)
  have ht : 1 ≤ t := le_max_left _ _
  have hct : |b| + 2 ≤ c*t := by
    rw [mul_comm]; exact (div_le_iff₀ hpos).mp (le_max_right _ _)
  have ht2 : 1 ≤ t^2 := by nlinarith [sq_nonneg (t-1)]
  have hbig : t^2 ≤ c*t^3 - b := by
    nlinarith [mul_le_mul_of_nonneg_right hct (sq_nonneg t),
      mul_nonneg (abs_nonneg b) (sub_nonneg.mpr ht2), le_abs_self b]
  obtain ⟨i, hi⟩ := hb ![t^3, t^3+t]
  rw [ev] at hi
  fin_cases i <;> simp [abs_of_nonneg (show 0 ≤ t by linarith),
    abs_of_nonneg (show 0 ≤ t^3+t by positivity)] at hi <;>
    nlinarith [mul_nonneg hpos.le (show 0 ≤ t by linarith)]
