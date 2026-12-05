import OMAStatements.S_oeis_a335870
import Mathlib

open OMA.S_oeis_a335870 Function in
theorem OMA.solution : type_of% @OMA.S_oeis_a335870.main := fun hC n => by
  have t (m : ℕ) : T^[3 * m] 1 = 1 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [mul_add, iterate_add_apply, show T^[3 * 1] 1 = 1 by decide, ih]
  have hex : ∃ k, 0 < k ∧ T^[k] n = T^[2 * k] n := by
    rcases n.eq_zero_or_pos with rfl | hp
    · exact ⟨1, one_pos, by decide⟩
    obtain ⟨j, hj⟩ := hC n hp
    have e : T^[3 * (j + 1)] n = T^[2 * j + 3] 1 := by
      rw [show 3 * (j + 1) = 2 * j + 3 + j by ring, iterate_add_apply, hj]
    refine ⟨3 * (j + 1), by omega, ?_⟩
    rw [two_mul, iterate_add_apply, e, ← iterate_add_apply,
      show 3 * (j + 1) + (2 * j + 3) = 2 * j + 3 + 3 * (j + 1) by ring, iterate_add_apply T (2 * j + 3), t]
  rw [a, dif_pos hex]
  exact_mod_cast (Nat.find_spec hex).1
