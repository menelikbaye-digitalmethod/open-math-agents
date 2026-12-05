import OMAStatements.S_mo_323029
import Mathlib
open OMA.S_mo_323029

theorem OMA.solution : type_of% @OMA.S_mo_323029.main := by
  intro K _ p r _ _ T hT
  let F := iterateFrobenius K p r
  have hF (x : K) : F x = x ^ (p ^ r) := iterateFrobenius_def p r x
  have hbr (n : ℕ) : bracket (p ^ r) T (n + 1) = F (bracket (p ^ r) T n) + (F T - T) := by
    change T ^ ((p ^ r) ^ (n + 1)) - T = F (T ^ ((p ^ r) ^ n) - T) + (F T - T)
    rw [map_sub, hF (T ^ ((p ^ r) ^ n)), pow_succ (p ^ r) n, pow_mul T]
    ring
  have hstep (n : ℕ) (z : K) :
      bracket (p ^ r) T (n + 1) * carlitz (p ^ r) T (n + 1) z =
        F (carlitz (p ^ r) T n z) - carlitz (p ^ r) T n z := by
    simp only [carlitz, hF]
    field_simp [hT n]
  have hd (n : ℕ) (z : K) :
      bracket (p ^ r) T (n + 1) * difference T (carlitz (p ^ r) T (n + 1)) z =
        F (difference T (carlitz (p ^ r) T n) z) - difference T (carlitz (p ^ r) T n) z +
          (F T - T) * F (carlitz (p ^ r) T n z) := by
    rw [difference, mul_sub, hstep, mul_left_comm, hstep, difference, map_sub, map_mul]
    ring
  have hzero (z : K) : difference T (carlitz (p ^ r) T 0) z = 0 := by
    simp [difference, carlitz]
  refine ⟨hzero, ?_⟩
  intro n z
  rw [← hF]
  induction n with
  | zero =>
      apply mul_left_cancel₀ (hT 0)
      rw [hd, hzero, map_zero, sub_zero, zero_add, hbr]
      simp [bracket]
  | succ n ih =>
      apply mul_left_cancel₀ (hT (n + 1))
      rw [hd, ih, hbr, add_mul, ← map_mul, hstep, map_sub]
