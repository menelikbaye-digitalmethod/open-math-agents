import OMAStatements.S_mo_232048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, hy⟩
  have h : (PowerSeries.X : PowerSeries ℂ) ^ 2 = y ^ 3 := sub_eq_zero.mp hy
  have h2 := congrArg PowerSeries.order h
  rw [PowerSeries.order_X_pow, PowerSeries.order_pow] at h2
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.order_eq_top.not.mpr hy0)
  rw [← hn] at h2
  have h3 : ((2 : ℕ) : ℕ∞) = ((3 * n : ℕ) : ℕ∞) := by
    rw [h2]; push_cast; rw [nsmul_eq_mul]; push_cast; ring
  have h4 : (2 : ℕ) = 3 * n := by exact_mod_cast h3
  omega
