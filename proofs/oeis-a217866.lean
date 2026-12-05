import OMAStatements.S_oeis_a217866
import Mathlib

open Real (log)

/-!
Proof. Write `f x = x * log x` and `D k = f (k + 1) - f k`. Each term `A217865 k = ⌊f (k + 1)⌋ - ⌊f k⌋` lies strictly
within `1` of `D k`. Since `f` is convex on `[0, ∞)`, `D` is monotone. If `A217865 i = n` and `A217865 j = n + 2`,
then `D i < n + 1 < D j`, so `j ≤ i` is impossible (it would give `D j ≤ D i`).
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a217866.main := by
  intro n i j _ _ hin hjn
  simp only [OMA.S_oeis_a217866.A217865, OMA.S_oeis_a217866.A050504] at hin hjn
  have D : Monotone fun k : ℕ => ((k + 1 : ℕ) : ℝ) * log ((k + 1 : ℕ) : ℝ) - k * log k := by
    refine monotone_nat_of_le_succ fun k => ?_
    have h := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr k.cast_nonneg)
      (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ k + 1 + 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, show (1 / 2 : ℝ) * k + 1 / 2 * (k + 1 + 1) = k + 1 by ring] at h
    push_cast
    linarith
  by_contra hji
  have := D (show j ≤ i by omega)
  have fl (a b : ℝ) : a - b - 1 < ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) ∧ ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) < a - b + 1 := by
    have := Int.floor_le a; have := Int.lt_floor_add_one a
    have := Int.floor_le b; have := Int.lt_floor_add_one b
    push_cast; constructor <;> linarith
  have := fl (((i + 1 : ℕ) : ℝ) * log ((i + 1 : ℕ) : ℝ)) (i * log i)
  have := fl (((j + 1 : ℕ) : ℝ) * log ((j + 1 : ℕ) : ℝ)) (j * log j)
  simp only [hin, hjn] at *
  push_cast at *
  linarith
