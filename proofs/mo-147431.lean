import OMAStatements.S_mo_147431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_147431.main := by
  intro Q hQ N
  obtain ⟨k, hk⟩ := hQ
  refine ⟨(k : ℚ), 1, Finset.Icc 1 (N + 1), ?_, ?_⟩
  · simp
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact ⟨by omega, k, hk, by simp⟩
