import OMAStatements.S_oeis_a370578
import Mathlib

/-! The witnesses come from the accepted proof in PR #31765. Each is checked
by evaluating the power in the corresponding modular ring. -/

private theorem witness (k : ℕ) (hk : 0 < k)
    (h : (3 : ZMod (k + 1)) ^ k + 1 = 0) :
    ∃ j : ℕ, 0 < j ∧ (j + 1) ∣ (3 ^ j + 1) ∧ j % 72 = k % 72 :=
  ⟨k, hk, (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h), rfl⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a370578.main := by
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness 1 (by decide) (by reduce_mod_char)
  · exact witness 3 (by decide) (by reduce_mod_char)
  · exact witness 5362888765 (by decide) (by reduce_mod_char)
  · exact witness 193264225 (by decide) (by reduce_mod_char)
  · exact witness 27 (by decide) (by reduce_mod_char)
  · exact witness 325963347733 (by decide) (by reduce_mod_char)
  · exact witness 17333186559533185 (by decide) (by reduce_mod_char)
  · exact witness 490371 (by decide) (by reduce_mod_char)
  · exact witness 24082420961005 (by decide) (by reduce_mod_char)
