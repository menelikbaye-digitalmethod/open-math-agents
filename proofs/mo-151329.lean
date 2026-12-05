import OMAStatements.S_mo_151329
import Mathlib
open scoped InnerProductSpace
theorem OMA.solution : type_of% @OMA.S_mo_151329.main := by
  intro E F G _ _ _ _ _ _ A A' B B' C C' hA hB hC w hw x
  dsimp only
  have h : ⟪A (A' x) + w • (B' (B x) + C' (C x)), x⟫_ℝ = ‖A' x‖ ^ 2 + w * (‖B x‖ ^ 2 + ‖C x‖ ^ 2) := by
    simp only [inner_add_left, real_inner_smul_left, hA, hB, hC, real_inner_self_eq_norm_sq]
  refine ⟨h, ⟨?_, ?_⟩⟩
  · intro hz
    rw [hz, inner_zero_left] at h
    have hn : 0 ≤ w * (‖B x‖ ^ 2 + ‖C x‖ ^ 2) := by positivity
    have ha : ‖A' x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖A' x‖]
    have hs : w * (‖B x‖ ^ 2 + ‖C x‖ ^ 2) = 0 := by linarith
    have hh := (mul_eq_zero.mp hs).resolve_left hw.ne'
    have hb : ‖B x‖ = 0 := by nlinarith [sq_nonneg ‖C x‖]
    have hc : ‖C x‖ = 0 := by nlinarith [sq_nonneg ‖B x‖]
    exact ⟨norm_eq_zero.mp (by simpa using ha), norm_eq_zero.mp hb, norm_eq_zero.mp hc⟩
  · rintro ⟨ha, hb, hc⟩
    simp [ha, hb, hc]
