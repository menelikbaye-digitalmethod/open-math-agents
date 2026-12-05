import OMAReductions.R_mo_94765_R2
import Mathlib

open OMA.S_mo_94765

/-! The finite range `b ≤ 60`, decided in one kernel computation over all pairs. -/

set_option synthInstance.maxSize 1000 in
theorem OMA.solution : OMA.R_mo_94765_R2.H1 := fun a b h1 h2 h3 h4 =>
  have ⟨n, h, g⟩ := (by decide +kernel : ∀ b < 61, ∀ a < b, a % 10 ≠ 0 → b % 10 ≠ 0 → ∃ n < b, 0 < n ∧ digitSum (n * a) ≠ digitSum (n * b)) b (by omega) a h1 h3 h4
  ⟨n, g.1, h, g.2⟩
