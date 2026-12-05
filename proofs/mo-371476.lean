import OMAStatements.S_mo_371476
import Mathlib
open OMA.S_mo_371476
private lemma calcBlock (χ : ℝ → ℝ) (a : ℤ → ℂ) (s : Bool) (j : ℕ) (x : ℝ) : block χ (H a) s j x = (if s then -Complex.I else Complex.I) * block χ a s j x := by
  unfold block
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hp := (Finset.mem_Icc.mp hm).1
  have hpos : (0 : ℤ) < (m : ℤ) := by omega
  cases s <;> simp [H, hpos, not_lt_of_ge hpos.le] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_371476.main := by
  intro χ _
  refine ⟨1, zero_lt_one, ?_⟩
  intro a M h
  rw [one_mul]
  constructor
  · simpa [H] using (le_trans (norm_nonneg (a 0)) h.1)
  · intro s j x
    rw [calcBlock, norm_mul]
    cases s <;> simpa using h.2 _ j x
